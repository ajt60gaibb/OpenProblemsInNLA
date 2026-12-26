import NLA.AC12.SuffixProfile

open Finset

set_option autoImplicit false

namespace NLA.AC12

section

variable {β ε : Type} [Fintype β] [Fintype ε] [DecidableEq β] [DecidableEq ε]

/-- Add a new suffix row and make one of the old common columns active. -/
def extendActive (A : β → ε → ℤ) (signs : Option ε → ℤ) : Option β → Option ε → ℤ
  | none, j => signs j
  | some _, none => 1
  | some i, some j => A i j

/-- Old active columns selected by an active mask after inserting a new row. -/
def oldActive (s : Finset (Option ε)) : Finset ε :=
  univ.filter fun j => some j ∈ s

@[simp] theorem mem_oldActive (s : Finset (Option ε)) (j : ε) :
    j ∈ oldActive s ↔ some j ∈ s := by simp [oldActive]

private def oldColumnFun (m : ℕ) : Fin m ⊕ Option ε → Fin (m + 1) ⊕ ε
  | .inl j => .inl j.castSucc
  | .inr none => .inl (Fin.last m)
  | .inr (some j) => .inr j

private def oldColumn (m : ℕ) : Fin m ⊕ Option ε ↪ Fin (m + 1) ⊕ ε where
  toFun := oldColumnFun m
  inj' := by
    intro x y h
    cases x with
    | inl i =>
        cases y with
        | inl j =>
            exact congrArg Sum.inl (Fin.castSucc_injective _ (Sum.inl.inj h))
        | inr j =>
            cases j with
            | none => exact (Fin.castSucc_ne_last i (Sum.inl.inj h)).elim
            | some j => contradiction
    | inr i =>
        cases y with
        | inl j =>
            cases i with
            | none => exact (Fin.castSucc_ne_last j (Sum.inl.inj h).symm).elim
            | some i => contradiction
        | inr j =>
            cases i <;> cases j <;> simp_all [oldColumnFun]

omit [Fintype ε] [DecidableEq ε] in
private theorem oldColumn_eq_inr (m : ℕ) (j : ε) (x : Fin m ⊕ Option ε) :
    oldColumn m x = Sum.inr j ↔ x = Sum.inr (some j) := by
  change oldColumnFun m x = Sum.inr j ↔ _
  cases x with
  | inl i => simp [oldColumnFun]
  | inr i => cases i <;> simp [oldColumnFun]

private def eraseSubtypeEquiv {ι : Type} [DecidableEq ι] (s : Finset ι) (j : ↥s) :
    {k : ↥s // k ≠ j} ≃ ↥(s.erase j.val) where
  toFun k := ⟨k.val.val, mem_erase.mpr ⟨fun h => k.property (Subtype.ext h), k.val.property⟩⟩
  invFun k := ⟨⟨k.val, (mem_erase.mp k.property).2⟩,
    fun h => (mem_erase.mp k.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def mapSubtypeEquiv {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (f : ι ↪ κ) (s : Finset ι) : ↥s ≃ ↥(s.map f) :=
  Equiv.ofBijective (fun j => ⟨f j.val, mem_map.mpr ⟨j.val, j.property, rfl⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    · intro j
      obtain ⟨i, hi, hj⟩ := mem_map.mp j.property
      exact ⟨⟨i, hi⟩, Subtype.ext hj⟩)

private theorem oldActive_erase {m : ℕ} (c : Finset (Fin m)) (s : Finset (Option ε))
    (j : Fin m ⊕ Option ε) :
    (((c.disjSum s).erase j).map (oldColumn m)).toRight =
      match j with
      | .inr (some a) => (oldActive s).erase a
      | _ => oldActive s := by
  ext k
  simp only [mem_toRight, mem_map, oldColumn_eq_inr, exists_eq_right, mem_erase, inr_mem_disjSum]
  cases j with
  | inl j => simp
  | inr j => cases j <;> simp

private theorem cofactor_eq_oldProfile {m : ℕ} (A : β → ε → ℤ) (signs : Option ε → ℤ)
    (c : Finset (Fin m)) (s : Finset (Option ε))
    (size : c.card + s.card = Fintype.card (Option β)) (j : ↥(c.disjSum s)) :
    matchingPermanent (fun i (k : {k : ↥(c.disjSum s) // k ≠ j}) =>
      withCommonColumns (extendActive A signs) (some i) k.val.val) =
        minorProfile (m + 1) A (match j.val with
          | .inr (some a) => (oldActive s).erase a
          | _ => oldActive s) := by
  classical
  let rem := (c.disjSum s).erase j.val
  let old := rem.map (oldColumn m)
  have oldSize : old.card = Fintype.card β := by
    change (rem.map (oldColumn m)).card = _
    rw [card_map, show rem = (c.disjSum s).erase j.val from rfl, card_erase_of_mem j.property,
      card_disjSum, size, Fintype.card_option]
    omega
  let e := (eraseSubtypeEquiv _ j).trans (mapSubtypeEquiv (oldColumn m) rem)
  have sameEntries (i : β) (k : {k : ↥(c.disjSum s) // k ≠ j}) :
      withCommonColumns (extendActive A signs) (some i) k.val.val =
        withCommonColumns A i (e k).val := by
    change withCommonColumns (extendActive A signs) (some i) k.val.val =
      withCommonColumns A i (oldColumnFun m k.val.val)
    cases k.val.val with
    | inl _ => rfl
    | inr z => cases z <;> rfl
  simp_rw [sameEntries]
  have reindexed := matchingPermanent_reindex
    (fun (i : β) (k : ↥old) => withCommonColumns A i k.val) (Equiv.refl β) e
  change (matchingPermanent fun i k => withCommonColumns A i (e k).val) = _ at reindexed
  rw [reindexed]
  have byProfile := matchingPermanent_disjSum_eq_profile
    (withCommonColumns A : β → (Fin (m + 1) ⊕ ε) → ℤ) (fun _ _ => rfl) old.toLeft old.toRight
    (by simpa only [← card_disjSum, toLeft_disjSum_toRight] using oldSize)
  rw [toLeft_disjSum_toRight] at byProfile
  rw [byProfile, Fintype.card_fin]
  change minorProfile (m + 1) A old.toRight = _
  exact congrArg (minorProfile (m + 1) A) (oldActive_erase c s j.val)

private theorem sum_selected_option (s : Finset (Option ε)) (f : Option ε → ℤ) :
    (∑ j ∈ s, f j) = (if none ∈ s then f none else 0) + ∑ j ∈ oldActive s, f (some j) := by
  calc
    _ = ∑ j : Option ε, if j ∈ s then f j else 0 := by
      rw [← sum_filter]
      simp
    _ = _ := by rw [Fintype.sum_option, oldActive, sum_filter]

/-- Exact transition of each valid coordinate under the extension by one row.
The first coefficient counts the common columns plus the newly active column
if selected. Every old active column contributes the coordinate with it erased. -/
theorem minorProfile_extend {m : ℕ} (A : β → ε → ℤ) (signs : Option ε → ℤ)
    (s : Finset (Option ε)) (fits : s.card ≤ Fintype.card (Option β))
    (available : Fintype.card (Option β) - s.card ≤ m) :
    minorProfile m (extendActive A signs) s =
      ((Fintype.card (Option β) - s.card : ℕ) +
        (if none ∈ s then signs none else 0)) * minorProfile (m + 1) A (oldActive s) +
      ∑ j ∈ oldActive s, signs (some j) * minorProfile (m + 1) A ((oldActive s).erase j) := by
  classical
  let c : Finset (Fin m) := (univ : Finset (Fin (Fintype.card (Option β) - s.card))).map
    (Fin.castLEEmb available)
  have csize : c.card = Fintype.card (Option β) - s.card := by simp [c]
  have size : c.card + s.card = Fintype.card (Option β) := csize ▸ Nat.sub_add_cancel fits
  have eqSelected : (matchingPermanent (fun i (j : ↥(c.disjSum s)) =>
      withCommonColumns (extendActive A signs) i j.val)) = minorProfile m (extendActive A signs) s := by
    simpa only [Fintype.card_fin, withCommonColumns, Sum.elim_inr] using matchingPermanent_disjSum_eq_profile
      (withCommonColumns (extendActive A signs) : Option β → (Fin m ⊕ Option ε) → ℤ)
      (fun _ _ => rfl) c s size
  rw [← eqSelected, matchingPermanent_option]
  simp_rw [cofactor_eq_oldProfile A signs c s size]
  let f (j : Fin m ⊕ Option ε) : ℤ := withCommonColumns (extendActive A signs) none j *
    minorProfile (m + 1) A (match j with
      | .inr (some a) => (oldActive s).erase a
      | _ => oldActive s)
  change (∑ j : ↥(c.disjSum s), f j.val) = _
  rw [← Fintype.sum_equiv (disjSumColumns c s) (fun j => f ((disjSumColumns c s) j).val)
    (fun j => f j.val) (fun _ => rfl), Fintype.sum_sum_type]
  have inlValue (j : ↥c) : ((disjSumColumns c s) (Sum.inl j)).val = Sum.inl j.val := rfl
  have inrValue (j : ↥s) : ((disjSumColumns c s) (Sum.inr j)).val = Sum.inr j.val := rfl
  have leftValue (j : ↥c) : f (Sum.inl j.val) = minorProfile (m + 1) A (oldActive s) := by
    simp [f, withCommonColumns]
  simp_rw [inlValue, inrValue, leftValue]
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun j => f (Sum.inr j)), sum_selected_option]
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, csize]
  by_cases hn : none ∈ s <;> simp [f, withCommonColumns, extendActive, hn, add_mul, add_assoc]

/-- The extension recurrence as a function of a stored profile alone. -/
def updateProfile (m r : ℕ) (q : Finset ε → ℤ) (signs : Option ε → ℤ)
    (s : Finset (Option ε)) : ℤ :=
  if s.card ≤ r + 1 ∧ r + 1 - s.card ≤ m then
    ((r + 1 - s.card : ℕ) + (if none ∈ s then signs none else 0)) * q (oldActive s) +
      ∑ j ∈ oldActive s, signs (some j) * q ((oldActive s).erase j)
  else 0

theorem minorProfile_extend_eq_update {m : ℕ} (A : β → ε → ℤ) (signs : Option ε → ℤ) :
    minorProfile m (extendActive A signs) =
      updateProfile m (Fintype.card β) (minorProfile (m + 1) A) signs := by
  funext s
  by_cases valid : s.card ≤ Fintype.card β + 1 ∧ Fintype.card β + 1 - s.card ≤ m
  · rw [updateProfile, if_pos valid, minorProfile_extend A signs s]
    · simp only [Fintype.card_option]
    · simpa only [Fintype.card_option] using valid.1
    · simpa only [Fintype.card_option] using valid.2
  · unfold minorProfile updateProfile
    rw [Fintype.card_option, if_neg valid, if_neg valid]

end

/-- Relabel both the suffix rows and the active columns. The count of
selected active columns and available common columns is unchanged. -/
theorem minorProfile_reindex {β ε ι κ : Type} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ε] [DecidableEq ι] [DecidableEq κ]
    (p : ℕ) (A : β → ε → ℤ) (rows : ι ≃ β) (cols : κ ≃ ε) (s : Finset κ) :
    minorProfile p (fun i j => A (rows i) (cols j)) s =
      minorProfile p A (s.map cols.toEmbedding) := by
  let t := s.map cols.toEmbedding
  have hrows := Fintype.card_congr rows
  have hcols : t.card = s.card := card_map _
  have v : (s.card ≤ Fintype.card ι ∧ Fintype.card ι - s.card ≤ p) ↔
      (t.card ≤ Fintype.card β ∧ Fintype.card β - t.card ≤ p) := by
    rw [hrows, hcols]
  change minorProfile p (fun i j => A (rows i) (cols j)) s = minorProfile p A t
  by_cases h : s.card ≤ Fintype.card ι ∧ Fintype.card ι - s.card ≤ p
  · rw [minorProfile, minorProfile, if_pos h, if_pos (v.mp h)]
    let e : (Fin (Fintype.card ι - s.card) ⊕ ↥s) ≃ (Fin (Fintype.card β - t.card) ⊕ ↥t) :=
      (finCongr (by rw [hrows, hcols])).sumCongr (mapSubtypeEquiv cols.toEmbedding s)
    let B := withCommonColumns (δ := Fin (Fintype.card β - t.card)) (fun (i : β) (j : ↥t) => A i j.val)
    change _ = matchingPermanent B
    refine Eq.trans ?_ (matchingPermanent_reindex B rows e)
    congr 1
    funext i j
    cases j <;> rfl
  · rw [minorProfile, minorProfile, if_neg h, if_neg (fun hv => h (v.mpr hv))]

section

variable {β ε : Type} [Fintype β] [Fintype ε] [DecidableEq β] [DecidableEq ε]

omit [Fintype ε] in
/-- Relabeling active columns relabels the indicated subset and preserves its minor. -/
theorem minorProfile_permute (m : ℕ) (A : β → ε → ℤ) (π : Equiv.Perm ε) (s : Finset ε) :
    minorProfile m (fun i j => A i (π j)) s = minorProfile m A (s.map π.toEmbedding) :=
  minorProfile_reindex m A (Equiv.refl β) π s

private theorem oldActive_map_option (π : Equiv.Perm ε) (s : Finset (Option ε)) :
    oldActive (s.map π.optionCongr.toEmbedding) = (oldActive s).map π.toEmbedding := by
  ext j
  rw [mem_oldActive, mem_map_equiv, mem_map_equiv, mem_oldActive]
  rfl

/-- The transition commutes with relabeling the old active columns.
The new column keeps its label, and the set of possible sign vectors is the same. -/
theorem updateProfile_permute (m r : ℕ) (q : Finset ε → ℤ) (signs : Option ε → ℤ)
    (π : Equiv.Perm ε) (s : Finset (Option ε)) :
    updateProfile m r (fun t => q (t.map π.toEmbedding)) (fun j => signs (π.optionCongr j)) s =
      updateProfile m r q signs (s.map π.optionCongr.toEmbedding) := by
  have hNone : none ∈ s.map π.optionCongr.toEmbedding ↔ none ∈ s := by
    rw [mem_map_equiv]
    rfl
  unfold updateProfile
  simp only [card_map, oldActive_map_option, hNone]
  by_cases valid : s.card ≤ r + 1 ∧ r + 1 - s.card ≤ m
  · simp only [if_pos valid, sum_map, map_erase, Equiv.optionCongr_apply, Option.map_none,
      Option.map_some, Equiv.toEmbedding_apply]
  · simp

end

end NLA.AC12

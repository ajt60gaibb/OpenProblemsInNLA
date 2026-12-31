import NLA.TR21.Patterns

/-! The partition of light summands by their smallest test coordinate. -/

open scoped BigOperators
open Finset

namespace NLA.Statements.TR21

variable {r L : ℕ} {n : Fin r → ℕ}

abbrev Position (n : Fin r → ℕ) := Σ j : Fin r, Fin (n j)

abbrev DyadicEncoding (n : Fin r → ℕ) (L : ℕ) :=
  Position n → Option (Fin (L + 1) × Bool)

noncomputable def signedDyadic (k : ℕ) (b : Bool) : ℝ :=
  if b then dyadic k else -dyadic k

@[simp] theorem abs_signedDyadic (k : ℕ) (b : Bool) :
    |signedDyadic k b| = dyadic k := by
  cases b <;> simp [signedDyadic, abs_of_pos (dyadic_pos k)]

noncomputable def encodedVectors (e : DyadicEncoding n L) : ModeVectors n :=
  fun j a ↦ match e ⟨j, a⟩ with
    | none => 0
    | some (k, b) => signedDyadic k.val b

theorem exists_encoding (x : ModeVectors n) (hx : ∀ j, DyadicVector L (x j)) :
    ∃ e : DyadicEncoding n L, encodedVectors e = x := by
  classical
  have h (p : Position n) : ∃ c : Option (Fin (L + 1) × Bool),
      (match c with | none => 0 | some (k, b) => signedDyadic k.val b) = x p.1 p.2 := by
    obtain hz | ⟨k, hk, hval⟩ := (hx p.1).2 p.2
    · exact ⟨none, hz.symm⟩
    · let a : Fin (L + 1) := ⟨k, by omega⟩
      by_cases hp : 0 ≤ x p.1 p.2
      · exact ⟨some (a, true), by simpa [signedDyadic, abs_of_nonneg hp] using hval.symm⟩
      · exact ⟨some (a, false), by
          simp only [signedDyadic, Bool.false_eq_true, if_false]
          rw [← hval, abs_of_neg (lt_of_not_ge hp), neg_neg]⟩
  choose e he using h
  exact ⟨e, funext fun j ↦ funext fun a ↦ he ⟨j, a⟩⟩

/-- The pattern πₖ retains precisely the coordinates at levels 0 through k. -/
def patternPrefix (e : DyadicEncoding n L) (k : Fin (L + 1)) : Pattern (Position n) k.val :=
  fun p ↦ match e p with
    | none => none
    | some (a, b) => if h : a ≤ k then some (⟨a.val, Nat.lt_succ_of_le h⟩, b) else none

def patternAt {P : Type*} {k : ℕ} (p : Pattern P k) (l : Fin (k + 1)) (i : P) : Option Bool :=
  match p i with
  | none => none
  | some (a, b) => if l = a then some b else none

theorem patternAt_prefix (e : DyadicEncoding n L) (k : Fin (L + 1))
    (l : Fin (k.val + 1)) (p : Position n) :
    patternAt (patternPrefix e k) l p = match e p with
      | none => none
      | some (a, b) => if l.val = a.val then some b else none := by
  cases h : e p with
  | none => simp [patternAt, patternPrefix, h]
  | some z =>
    obtain ⟨a, b⟩ := z
    by_cases ha : a ≤ k
    · simp [patternAt, patternPrefix, h, ha, Fin.ext_iff]
    · have hne : l.val ≠ a.val := by omega
      simp [patternAt, patternPrefix, h, ha, hne]

noncomputable def prefixCoordinate (k : ℕ) (p : Pattern (Position n) k)
    (i : Position n) : ℝ :=
  ∑ l : Fin (k + 1), match patternAt p l i with
    | none => 0
    | some b => signedDyadic l.val b

private theorem prefix_isSome_iff (e : DyadicEncoding n L) (k : Fin (L + 1))
    (l : Fin (k.val + 1)) (p : Position n) :
    ((patternAt (patternPrefix e k) l p).isSome = true) ↔
      ∃ a : Fin (L + 1), ∃ b, e p = some (a, b) ∧ a.val = l.val := by
  cases h : e p with
  | none => simp [patternAt_prefix, h]
  | some c =>
    obtain ⟨a, b⟩ := c
    by_cases hl : l.val = a.val <;> simp [patternAt_prefix, h, hl, eq_comm]

private theorem prefixCoordinate_of_visible (e : DyadicEncoding n L) (k : Fin (L + 1))
    (j : Fin r) (a : Fin (n j)) (h : ∃ l, (patternAt (patternPrefix e k) l ⟨j, a⟩).isSome = true) :
    prefixCoordinate k.val (patternPrefix e k) ⟨j, a⟩ = encodedVectors e j a := by
  classical
  obtain ⟨l, hl⟩ := h
  obtain ⟨d, b, he, hd⟩ := (prefix_isSome_iff e k l ⟨j, a⟩).mp hl
  unfold prefixCoordinate
  rw [sum_eq_single l]
  · simp [patternAt_prefix, encodedVectors, he, hd]
  · intro l' _ hne
    have hval : l'.val ≠ d.val := fun h ↦ hne (Fin.ext (h.trans hd))
    simp [patternAt_prefix, he, hval]
  · simp

/-- The coefficients determined by a visible pattern at level `k`.
Only tuples with all coordinates visible and at least one at level `k`
contribute to this group. -/
noncomputable def patternProduct (k : ℕ) (p : Pattern (Position n) k)
    (i : TensorIndex r n) : ℝ := by
  classical
  exact if (∀ j, ∃ l, (patternAt p l ⟨j, i j⟩).isSome = true) ∧
      (∃ j, (patternAt p ⟨k, Nat.lt_succ_self k⟩ ⟨j, i j⟩).isSome = true) then
    ∏ j, prefixCoordinate k p ⟨j, i j⟩ else 0

private theorem group_isSome_iff (e : DyadicEncoding n L) (i : TensorIndex r n)
    (d : Fin r → Fin (L + 1)) (sign : Fin r → Bool)
    (he : ∀ j, e ⟨j, i j⟩ = some (d j, sign j)) (k : Fin (L + 1)) (hr : 0 < r) :
    ((∀ j, ∃ l, (patternAt (patternPrefix e k) l ⟨j, i j⟩).isSome = true) ∧
      (∃ j, (patternAt (patternPrefix e k) ⟨k.val, Nat.lt_succ_self _⟩ ⟨j, i j⟩).isSome = true)) ↔
      k = univ.sup d := by
  classical
  have h (j : Fin r) (l : Fin (k.val + 1)) :
      ((patternAt (patternPrefix e k) l ⟨j, i j⟩).isSome = true) ↔ l.val = (d j).val := by
    by_cases hv : l.val = (d j).val <;> simp [patternAt_prefix, he, hv]
  simp only [h]
  constructor
  · rintro ⟨hvis, ⟨j, hj⟩⟩
    apply le_antisymm
    · exact (Fin.ext hj).le.trans (le_sup (mem_univ j))
    · apply Finset.sup_le
      intro j _
      obtain ⟨l, hl⟩ := hvis j
      show (d j).val ≤ k.val
      have := l.isLt
      omega
  · intro hk
    subst k
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj : d j ≤ univ.sup d := le_sup (mem_univ j)
      exact ⟨⟨(d j).val, Nat.lt_succ_of_le hj⟩, rfl⟩
    · obtain ⟨j, -, hj⟩ := exists_mem_eq_sup univ ⟨⟨0, hr⟩, mem_univ _⟩ d
      exact ⟨j, congrArg Fin.val hj⟩

theorem dyadic_antitone : Antitone dyadic :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem patternProduct_eq_of_present (e : DyadicEncoding n L)
    (i : TensorIndex r n) (d : Fin r → Fin (L + 1)) (b : Fin r → Bool)
    (he : ∀ j, e ⟨j, i j⟩ = some (d j, b j)) (hr : 0 < r) (k : Fin (L + 1)) :
    patternProduct k.val (patternPrefix e k) i =
      if k = univ.sup d then coordinateProduct (encodedVectors e) i else 0 := by
  unfold patternProduct
  by_cases hk : k = univ.sup d
  · have hv := (group_isSome_iff e i d b he k hr).mpr hk
    simp only [if_pos hv, if_pos hk]
    apply prod_congr rfl
    exact fun j _ ↦ prefixCoordinate_of_visible e k j (i j) (hv.1 j)
  · simp only [if_neg hk, if_neg (mt (group_isSome_iff e i d b he k hr).mp hk)]

/-- Each clipped light summand appears in exactly one contributing group.
Tuples with a zero coordinate have zero contribution to every group. -/
theorem sum_clip_patternProduct_eq_lightEntry (hr : 0 < r) (e : DyadicEncoding n L)
    (t : Tensor r n) (s : ℝ) (i : TensorIndex r n) :
    (∑ k : Fin (L + 1), clipAt (dyadic k.val ^ 2)
      (t i * (patternProduct k.val (patternPrefix e k) i / s))) =
      lightEntry t (encodedVectors e) s i := by
  classical
  by_cases h : ∀ j, (e ⟨j, i j⟩).isSome = true
  · have hs (j : Fin r) : ∃ d : Fin (L + 1), ∃ b, e ⟨j, i j⟩ = some (d, b) := by
      specialize h j
      cases he : e ⟨j, i j⟩ with
      | none => simp [he] at h
      | some p => exact ⟨p.1, p.2, rfl⟩
    choose d b he using hs
    let k₀ := univ.sup d
    have hgroup (k : Fin (L + 1)) : patternProduct k.val (patternPrefix e k) i =
        if k = k₀ then coordinateProduct (encodedVectors e) i else 0 :=
      patternProduct_eq_of_present e i d b he hr k
    rw [sum_eq_single k₀]
    · rw [hgroup, if_pos rfl]
      have hcut :
          (∀ j, |t i * coordinateProduct (encodedVectors e) i / s| ≤
              encodedVectors e j (i j) ^ 2) ↔
            |t i * coordinateProduct (encodedVectors e) i / s| ≤ dyadic k₀.val ^ 2 := by
        have hsq (j : Fin r) : encodedVectors e j (i j) ^ 2 = dyadic (d j).val ^ 2 := by
          rw [← sq_abs (encodedVectors e j (i j))]
          simp [encodedVectors, he j]
        simp only [hsq]
        constructor
        · obtain ⟨j, -, hj⟩ := exists_mem_eq_sup univ ⟨⟨0, hr⟩, mem_univ _⟩ d
          exact fun h ↦ by simpa [k₀, hj] using h j
        · intro h j
          exact h.trans (pow_le_pow_left₀ (dyadic_pos _).le
            (dyadic_antitone (show d j ≤ k₀ from le_sup (f := d) (mem_univ j))) 2)
      unfold lightEntry clipAt
      have hmul : t i * (coordinateProduct (encodedVectors e) i / s) =
          t i * coordinateProduct (encodedVectors e) i / s := by ring
      by_cases hc : |t i * coordinateProduct (encodedVectors e) i / s| ≤ dyadic k₀.val ^ 2
      · simp only [hmul, if_pos hc, if_pos (hcut.mpr hc)]
      · simp only [hmul, if_neg hc, if_neg (mt hcut.mp hc)]
    · intro k _ hk
      simp [hgroup, hk, clipAt]
    · simp
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have he : e ⟨j, i j⟩ = none := by cases h' : e ⟨j, i j⟩ <;> simp_all
    have hprod : coordinateProduct (encodedVectors e) i = 0 := by
      apply prod_eq_zero (mem_univ j)
      simp [encodedVectors, he]
    have hPattern (k : Fin (L + 1)) : patternProduct k.val (patternPrefix e k) i = 0 := by
      unfold patternProduct
      have hnot : ¬ ∀ j, ∃ l, (patternAt (patternPrefix e k) l ⟨j, i j⟩).isSome = true := by
        intro hp
        simpa [patternAt_prefix, he] using hp j
      simp [hnot]
    simp [hprod, hPattern, clipAt, lightEntry]

theorem sum_patternProduct_sq (hr : 0 < r) (e : DyadicEncoding n L)
    (i : TensorIndex r n) :
    (∑ k : Fin (L + 1), (patternProduct k.val (patternPrefix e k) i) ^ 2) =
      coordinateProduct (encodedVectors e) i ^ 2 := by
  classical
  by_cases h : ∀ j, (e ⟨j, i j⟩).isSome = true
  · have hs (j : Fin r) : ∃ d : Fin (L + 1), ∃ b, e ⟨j, i j⟩ = some (d, b) := by
      specialize h j
      cases he : e ⟨j, i j⟩ with
      | none => simp [he] at h
      | some p => exact ⟨p.1, p.2, rfl⟩
    choose d b he using hs
    let k₀ := univ.sup d
    have hgroup (k : Fin (L + 1)) : patternProduct k.val (patternPrefix e k) i =
        if k = k₀ then coordinateProduct (encodedVectors e) i else 0 :=
      patternProduct_eq_of_present e i d b he hr k
    rw [sum_eq_single k₀]
    · simp [hgroup]
    · intro k _ hk
      simp [hgroup, hk]
    · simp
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have he : e ⟨j, i j⟩ = none := by cases h' : e ⟨j, i j⟩ <;> simp_all
    have hprod : coordinateProduct (encodedVectors e) i = 0 := by
      apply prod_eq_zero (mem_univ j)
      simp [encodedVectors, he]
    have hPattern (k : Fin (L + 1)) : patternProduct k.val (patternPrefix e k) i = 0 := by
      unfold patternProduct
      have hnot : ¬ ∀ j, ∃ l, (patternAt (patternPrefix e k) l ⟨j, i j⟩).isSome = true := by
        intro hp
        simpa [patternAt_prefix, he] using hp j
      simp [hnot]
    simp [hprod, hPattern]

end NLA.Statements.TR21

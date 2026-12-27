import NLA.AC12.RowExpansion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum

open Finset

set_option autoImplicit false

namespace NLA.AC12

section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The permanent as a sum of matchings. If the two index types have unequal
cardinalities there are no matchings and the sum is zero. -/
def matchingPermanent (A : α → γ → ℤ) : ℤ :=
  ∑ e : α ≃ γ, ∏ i, A i (e i)

/-- The matching convention agrees with the ordinary square permanent. -/
theorem matchingPermanent_square (A : Matrix γ γ ℤ) : matchingPermanent A = A.permanent := by
  rw [← Matrix.permanent_transpose]
  rfl

/-- Matching sums are invariant under independent relabeling of both indices. -/
theorem matchingPermanent_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : α → γ → ℤ) (rows : ι ≃ α) (cols : κ ≃ γ) :
    matchingPermanent (fun i j => A (rows i) (cols j)) = matchingPermanent A := by
  unfold matchingPermanent
  apply Fintype.sum_equiv (Equiv.equivCongr rows cols)
  intro e
  apply Fintype.prod_equiv rows
  intro i
  simp

/-- There is no matching if the row and column cardinalities differ. -/
theorem matchingPermanent_eq_zero_of_card_ne (A : α → γ → ℤ)
    (h : Fintype.card α ≠ Fintype.card γ) : matchingPermanent A = 0 := by
  have : IsEmpty (α ≃ γ) := ⟨fun e => h (Fintype.card_congr e)⟩
  simp [matchingPermanent]

private def suffixColumns (e : (α ⊕ β) ≃ γ) : Finset γ :=
  univ.image fun j : β => e (Sum.inr j)

private def joinMatching
    (pair : Σ s : Finset γ, (α ≃ {j // j ∉ s}) × (β ≃ {j // j ∈ s})) :
    (α ⊕ β) ≃ γ :=
  let complements := (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ pair.1))
  (pair.2.1.sumCongr pair.2.2).trans complements

omit [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] in
private theorem joinMatching_inl
    (s : Finset γ) (e : α ≃ {j // j ∉ s}) (f : β ≃ {j // j ∈ s}) (i : α) :
    joinMatching ⟨s, e, f⟩ (Sum.inl i) = (e i).val := rfl

omit [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] in
private theorem joinMatching_inr
    (s : Finset γ) (e : α ≃ {j // j ∉ s}) (f : β ≃ {j // j ∈ s}) (i : β) :
    joinMatching ⟨s, e, f⟩ (Sum.inr i) = (f i).val := rfl

omit [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq β] in
private theorem suffixColumns_joinMatching
    (s : Finset γ) (e : α ≃ {j // j ∉ s}) (f : β ≃ {j // j ∈ s}) :
    suffixColumns (joinMatching ⟨s, e, f⟩) = s := by
  ext j
  unfold suffixColumns
  simp only [mem_image, mem_univ, true_and, joinMatching_inr]
  constructor
  · rintro ⟨i, rfl⟩
    exact (f i).property
  · intro hj
    let x : {j // j ∈ s} := ⟨j, hj⟩
    exact ⟨f.symm x, congrArg Subtype.val (f.apply_symm_apply x)⟩

omit [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq β] in
private theorem joinMatching_bijective :
    Function.Bijective (joinMatching (α := α) (β := β) (γ := γ)) := by
  constructor
  · rintro ⟨s, e, f⟩ ⟨t, g, h⟩ eq
    have cols : s = t := by
      simpa only [suffixColumns_joinMatching] using congrArg suffixColumns eq
    subst t
    congr 1
    apply Prod.ext
    · ext i
      have eqi := Equiv.congr_fun eq (Sum.inl i)
      simpa only [joinMatching_inl] using eqi
    · ext i
      have eqi := Equiv.congr_fun eq (Sum.inr i)
      simpa only [joinMatching_inr] using eqi
  · intro e
    let s := suffixColumns e
    have right (i : β) : e (Sum.inr i) ∈ s := mem_image_of_mem _ (mem_univ i)
    have left (i : α) : e (Sum.inl i) ∉ s := by
      intro h
      obtain ⟨j, _, hj⟩ := mem_image.mp h
      have impossible := e.injective hj
      cases impossible
    let l : α ≃ {j // j ∉ s} := Equiv.ofBijective (fun i => ⟨e (Sum.inl i), left i⟩) (by
      constructor
      · intro i j h
        exact Sum.inl.inj (e.injective (congrArg Subtype.val h))
      · intro j
        obtain ⟨i, hi⟩ := e.surjective j.val
        cases i with
        | inl i => exact ⟨i, Subtype.ext hi⟩
        | inr i => exact (j.property (hi ▸ right i)).elim)
    let r : β ≃ {j // j ∈ s} := Equiv.ofBijective (fun i => ⟨e (Sum.inr i), right i⟩) (by
      constructor
      · intro i j h
        exact Sum.inr.inj (e.injective (congrArg Subtype.val h))
      · intro j
        obtain ⟨i, _, hi⟩ := mem_image.mp j.property
        exact ⟨i, Subtype.ext hi⟩)
    refine ⟨⟨s, l, r⟩, ?_⟩
    ext i : 1
    cases i <;> rfl

/-- Partition the matchings by the columns hit by the suffix rows. -/
theorem matchingPermanent_split (A : (α ⊕ β) → γ → ℤ) :
    matchingPermanent A = ∑ s : Finset γ,
      matchingPermanent (fun i (j : {j // j ∉ s}) => A (Sum.inl i) j.val) *
      matchingPermanent (fun i (j : {j // j ∈ s}) => A (Sum.inr i) j.val) := by
  classical
  let e := Equiv.ofBijective _ (joinMatching_bijective (α := α) (β := β) (γ := γ))
  calc
    matchingPermanent A =
        ∑ p : Σ s : Finset γ, (α ≃ {j // j ∉ s}) × (β ≃ {j // j ∈ s}),
          (∏ i, A (Sum.inl i) (p.2.1 i).val) * (∏ i, A (Sum.inr i) (p.2.2 i).val) := by
      unfold matchingPermanent
      symm
      apply Fintype.sum_equiv e
      rintro ⟨s, l, r⟩
      rw [Fintype.prod_sum_type]
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      unfold matchingPermanent
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- Expand a matching sum at a distinguished first row. -/
theorem matchingPermanent_option (A : Option α → γ → ℤ) :
    matchingPermanent A = ∑ j : γ,
      A none j * matchingPermanent (fun i (k : {k // k ≠ j}) => A (some i) k.val) := by
  classical
  let e : (Σ j : γ, α ≃ {k // k ≠ j}) ≃ (Option α ≃ γ) :=
    (Equiv.sigmaCongrRight fun j => (Equiv.optionSubtype j).symm).trans
      (Equiv.sigmaFiberEquiv fun f : Option α ≃ γ => f none)
  calc
    matchingPermanent A = ∑ p : Σ j : γ, α ≃ {k // k ≠ j},
        A none p.1 * ∏ i, A (some i) (p.2 i).val := by
      unfold matchingPermanent
      symm
      apply Fintype.sum_equiv e
      rintro ⟨j, g⟩
      rw [Fintype.prod_option]
      simp [e]
    _ = _ := by simp only [Fintype.sum_sigma, matchingPermanent, Finset.mul_sum]

/-- Signed entries bound the absolute contribution of the complementary rows
by their number of possible matchings. -/
theorem matchingPermanent_abs_le_factorial (A : α → γ → ℤ)
    (entry : ∀ i j, |A i j| ≤ 1) :
    |matchingPermanent A| ≤ ((Fintype.card α).factorial : ℤ) := by
  classical
  by_cases h : Nonempty (α ≃ γ)
  · let e := Classical.choice h
    have cardMatching : Fintype.card (α ≃ γ) = (Fintype.card α).factorial :=
      (Fintype.card_congr (Equiv.equivCongr (Equiv.refl α) e.symm)).trans Fintype.card_perm
    calc
      |matchingPermanent A| ≤ ∑ f : α ≃ γ, |∏ i, A i (f i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f : α ≃ γ, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro f _
        rw [Finset.abs_prod]
        exact Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => entry i (f i)
      _ = _ := by simp [cardMatching]
  · have : IsEmpty (α ≃ γ) := not_nonempty_iff.mp h
    simp [matchingPermanent]

/-- The suffix mass yields a sound upper bound for the absolute permanent of
any completion with entries of magnitude at most one. -/
theorem matchingPermanent_suffixBound (A : (α ⊕ β) → γ → ℤ)
    (entry : ∀ i j, |A (Sum.inl i) j| ≤ 1) :
    |matchingPermanent A| ≤ ((Fintype.card α).factorial : ℤ) *
      ∑ s : Finset γ, |matchingPermanent (fun i (j : {j // j ∈ s}) => A (Sum.inr i) j.val)| := by
  rw [matchingPermanent_split, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro s _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (matchingPermanent_abs_le_factorial _ fun i j => entry i j.val) (abs_nonneg _)

end

end NLA.AC12

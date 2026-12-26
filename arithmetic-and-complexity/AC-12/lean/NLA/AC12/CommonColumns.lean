import NLA.AC12.Terminal

open Finset

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.AC12

/-- Columns agreeing throughout the suffix give equal first-row cofactors. -/
theorem cofactors_eq_of_equal_suffix_columns {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (first second : Fin (n + 1))
    (equalSuffix : ∀ i : Fin n, A i.succ first = A i.succ second) :
    cofactors A first = cofactors A second := by
  let drop (j : Fin (n + 1)) : Fin n ≃ {k // k ≠ j} :=
    Equiv.ofBijective (fun k => ⟨j.succAbove k, j.succAbove_ne k⟩)
      ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
        fun k => by
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq k.property
          exact ⟨i, Subtype.ext hi⟩⟩
  let swap : Equiv.Perm (Fin (n + 1)) := Equiv.swap first second
  let swapExcept : {k // k ≠ first} ≃ {k // k ≠ second} :=
    swap.subtypeEquiv fun k => by
      have h : swap first = second := Equiv.swap_apply_left first second
      constructor
      · intro hk heq
        exact hk (swap.injective (heq.trans h.symm))
      · intro hk heq
        exact hk ((congrArg swap heq).trans h)
  let rename : Equiv.Perm (Fin n) :=
    (drop first).trans (swapExcept.trans (drop second).symm)
  have relabel (j : Fin n) :
      second.succAbove (rename j) = swap (first.succAbove j) :=
    congrArg Subtype.val ((drop second).apply_symm_apply (swapExcept (drop first j)))
  let minor := A.submatrix Fin.succ second.succAbove
  have matrixEq : A.submatrix Fin.succ first.succAbove = minor.submatrix id rename := by
    apply Matrix.ext
    intro i j
    change A i.succ (first.succAbove j) = A i.succ (second.succAbove (rename j))
    rw [relabel]
    by_cases h : first.succAbove j = second
    · rw [h]
      exact (equalSuffix i).symm.trans (congrArg (A i.succ) (Equiv.swap_apply_right first second)).symm
    · rw [Equiv.swap_apply_of_ne_of_ne (first.succAbove_ne j) h]
  change (A.submatrix Fin.succ first.succAbove).permanent = minor.permanent
  rw [matrixEq, Matrix.permanent_permute_rows]

/-- An expansion along the first row only needs one evaluation for columns
that consist entirely of ones. This is the common-column term of the suffix
recurrence. -/
theorem permanent_expandRowZero_groupCommon {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (common : Finset (Fin (n + 1))) (reference : Fin (n + 1))
    (reference_mem : reference ∈ common)
    (allOnes : ∀ j ∈ common, ∀ i, A i j = 1) :
    A.permanent =
      (common.card : ℤ) * cofactors A reference + ∑ j ∈ commonᶜ, A 0 j * cofactors A j := by
  rw [permanent_expandRowZero]
  change (∑ j, A 0 j * cofactors A j) = _
  rw [← Finset.sum_add_sum_compl common]
  congr 1
  calc
    (∑ j ∈ common, A 0 j * cofactors A j) = ∑ _j ∈ common, cofactors A reference := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [allOnes j hj 0, one_mul]
      exact cofactors_eq_of_equal_suffix_columns A j reference fun i => by
        rw [allOnes j hj, allOnes reference reference_mem]
    _ = _ := by simp

#assert_trust kernel cofactors_eq_of_equal_suffix_columns
#assert_trust kernel permanent_expandRowZero_groupCommon

end NLA.AC12

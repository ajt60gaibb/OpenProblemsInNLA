import NLA.AC12.Definitions
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

set_option autoImplicit false

namespace NLA.AC12

theorem permanent_expandColumnZero {R : Type} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ i : Fin (n + 1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Equiv.coe_refl, Fin.succAbove_zero, Matrix.submatrix_apply, id]
  · rw [← Matrix.permanent_permute_cols i.cycleRange, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Matrix.submatrix_apply, id,
      Fin.succAbove_cycleRange]

/-- An unsigned Laplace expansion suitable for the first-row cofactor test. -/
theorem permanent_expandRowZero {R : Type} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ j : Fin (n + 1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, permanent_expandColumnZero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.permanent_transpose (A.submatrix Fin.succ j.succAbove)]
  rfl

/-- Multiply the last column by its last entry. -/
def normalizeLastColumn {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  A.updateCol (Fin.last n) (A (Fin.last n) (Fin.last n) • fun i => A i (Fin.last n))

theorem normalizeLastColumn_permanent {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (normalizeLastColumn A).permanent = A (Fin.last n) (Fin.last n) * A.permanent := by
  rw [normalizeLastColumn, Matrix.permanent_updateCol_smul, Matrix.updateCol_eq_self]

theorem normalizeLastColumn_properties {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (sign : IsSign A) (shape : PositiveBelowDiagonal A) :
    IsSign (normalizeLastColumn A) ∧ PositiveBelowDiagonal (normalizeLastColumn A) ∧
      (∀ j, normalizeLastColumn A (Fin.last n) j = 1) ∧
      (normalizeLastColumn A).permanent.natAbs = A.permanent.natAbs := by
  have unchanged (i j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
      normalizeLastColumn A i j = A i j := Matrix.updateCol_ne hj
  have atLast (i : Fin (n + 1)) :
      normalizeLastColumn A i (Fin.last n) =
        A (Fin.last n) (Fin.last n) * A i (Fin.last n) := Matrix.updateCol_self
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hj : j = Fin.last n
    · rw [hj, atLast]
      rcases sign (Fin.last n) (Fin.last n) with h | h <;>
        rcases sign i (Fin.last n) with hi | hi <;> simp [h, hi]
    · rw [unchanged i j hj]
      exact sign i j
  · intro i j hj
    have hlast : j ≠ Fin.last n := fun h => (not_lt_of_ge (Fin.le_last i)) (h ▸ hj)
    rw [unchanged i j hlast]
    exact shape i j hj
  · intro j
    by_cases hj : j = Fin.last n
    · rw [hj, atLast]
      rcases sign (Fin.last n) (Fin.last n) with h | h <;> simp [h]
    · rw [unchanged (Fin.last n) j hj]
      exact shape (Fin.last n) j (lt_of_le_of_ne (Fin.le_last j) hj)
  · rw [normalizeLastColumn_permanent, Int.natAbs_mul]
    rcases sign (Fin.last n) (Fin.last n) with h | h <;> simp [h]

end NLA.AC12

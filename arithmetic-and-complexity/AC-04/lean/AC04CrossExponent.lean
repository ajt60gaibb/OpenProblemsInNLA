import AlgebraicComplexity.MatrixMultiplication.BilinearAlgorithm
import AlgebraicComplexity.MatrixMultiplication.Exponent
import OAI.LinearAlgebra.MatrixExponent.FieldExtension

/-!
Finite-coordinate bridge from the Ahle matrix multiplication tensors to the
formal-division exponent of the 24 November OpenAI release.
-/

namespace AlgebraicComplexity

open Tensor Filter

theorem formalDivision_rankLE_of_rankLE {K : Type*} [Field K] {n r : ℕ}
    (h : RankLE r (matrixMultiplication (K := K) n n n)) :
    OAI.LinearAlgebra.MatrixExponent.RankLE K n r := by
  obtain ⟨a, ha⟩ := (matrixMultiplication_rankLE_iff_exists_algorithm (K := K) n n n r).mp h
  rw [matrixProductMap_eq_bilinearMapOfCoeff, BilinearAlgorithm.computes_iff_coeff] at ha
  change OAI.LinearAlgebra.MatrixExponent.Rectangle.RankLE K n n n r
  refine ⟨a.f, a.g, fun t z ↦ a.w t z.swap, ?_⟩
  intro x y z
  have hc := ha x y z.swap
  simp only [mmCoeff, Prod.fst_swap, Prod.snd_swap] at hc
  simp only [show (x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2) ↔
      (x.2 = y.1 ∧ y.2 = z.2 ∧ z.1 = x.1) by aesop]
  rw [hc]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

theorem two_lt_omega_of_formalDivision_lower (K : Type*) [Field K]
    (hlower : 9 / 4 ≤ OAI.LinearAlgebra.MatrixExponent.omega K) : 2 < omega K := by
  by_contra! h
  have hs : omega K < 17 / 8 := lt_of_le_of_lt h (by norm_num)
  obtain ⟨_, C, hC, hbound⟩ := matrixExponentLE_of_omega_lt K hs
  have htend := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop C)
  let n := max N 2
  have hn : 2 ≤ n := le_max_right _ _
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpower : C < (n : ℝ) ^ (1 / 8 : ℝ) := hN n (le_max_left _ _)
  have hrank : (squareMatrixRankSequence K n : ℝ) < (n : ℝ) ^ (9 / 4 : ℝ) := by
    calc
      (squareMatrixRankSequence K n : ℝ) ≤ C * (n : ℝ) ^ (17 / 8 : ℝ) := hbound n (by omega)
      _ < (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (17 / 8 : ℝ) :=
        mul_lt_mul_of_pos_right hpower (Real.rpow_pos_of_pos hnp _)
      _ = (n : ℝ) ^ (9 / 4 : ℝ) := by rw [← Real.rpow_add hnp]; norm_num
  have hexponent := (OAI.LinearAlgebra.MatrixExponent.omega_lt_iff_rank
    (F := K) (s := 9 / 4)).mpr
    ⟨n, squareMatrixRankSequence K n, hn, formalDivision_rankLE_of_rankLE (rank_spec _), hrank⟩
  exact (not_lt_of_ge hlower) hexponent

#print axioms two_lt_omega_of_formalDivision_lower

end AlgebraicComplexity

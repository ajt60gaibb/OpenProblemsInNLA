import NLA.Proofs.SP13.AccretiveDeterminant
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The finite exceptional-eigenvalue bound for the Hermitian conjugate of
a positive semidefinite matrix. -/

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace NLA.Proofs.SP13

private theorem norm_det_one_add_imag_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) :
    ‖(1 + Complex.I • K).det‖ ^ 2 = ∏ i : ι, (1 + (hK.eigenvalues i) ^ 2) := by
  rw [det_one_add_smul_of_isHermitian hK, norm_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.sq_norm, mul_comm Complex.I, ← Complex.ofReal_one,
    Complex.normSq_add_mul_I, one_pow]

/-- The log determinant bounds the number of eigenvalues of `K` outside
the unit interval when `B + iK` is upper triangular and `B` is positive
semidefinite. The zero diagonal normalizes the triangular conjugate. -/
theorem triangular_sum_log_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {B K : Matrix ι ι ℂ} (hB : B.PosSemidef) (hK : K.IsHermitian)
    (htri : (B + Complex.I • K).IsUpperTriangular) (hdiag : ∀ i, K i i = 0) :
    ∑ i : ι, Real.log (1 + (hK.eigenvalues i) ^ 2) ≤ 2 * B.trace.re := by
  have hs : (Complex.I • K)ᴴ = -(Complex.I • K) := by
    rw [Matrix.conjTranspose_smul, hK, Complex.star_def, Complex.conj_I, neg_smul]
  have hadd : (Complex.I • K + (Complex.I • K)ᴴ).PosSemidef := by
    rw [hs, add_neg_cancel]
    exact Matrix.PosSemidef.zero
  have hinv : IsUnit (1 + Complex.I • K).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have h := one_le_norm_det_one_add_of_accretive hadd
    have h' : (1 : ℝ) ≤ 0 := by simpa [hzero] using h
    linarith
  have hH : (1 + Complex.I • K + (1 + Complex.I • K)ᴴ).PosSemidef := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hs]
    convert (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef).add
      Matrix.PosSemidef.one using 1
    abel
  have hcomparison := norm_det_le_norm_det_add_of_accretive hH hinv hB
  have hEq : 1 + Complex.I • K + B = 1 + (B + Complex.I • K) := by abel
  rw [hEq] at hcomparison
  have htri' : (1 + (B + Complex.I • K)).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simpa [Matrix.one_apply, hne] using htri hij
  have hBdiag (i : ι) : 0 ≤ (B i i).re := (Complex.nonneg_iff.mp hB.diag_nonneg).1
  have hnorm : ‖(1 + (B + Complex.I • K)).det‖ = ∏ i : ι, (1 + (B i i).re) := by
    rw [Matrix.det_of_isUpperTriangular htri', norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hreal : B i i = ((B i i).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).2.symm
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, hdiag, smul_zero,
      add_zero]
    conv_lhs => rw [hreal, ← Complex.ofReal_one, ← Complex.ofReal_add]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hBdiag i])]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcomparison 2
  rw [norm_det_one_add_imag_sq hK, hnorm] at hsq
  have hprod : 0 < ∏ i : ι, (1 + (hK.eigenvalues i) ^ 2) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have hlog := Real.log_le_log hprod hsq
  rw [Real.log_prod (fun i _ => by positivity), Real.log_pow,
    Real.log_prod (fun i _ => by linarith [hBdiag i])] at hlog
  norm_cast at hlog
  have hlogs : ∑ i : ι, Real.log (1 + (B i i).re) ≤ ∑ i : ι, (B i i).re := by
    apply Finset.sum_le_sum
    intro i _
    simpa using Real.log_le_sub_one_of_pos (by linarith [hBdiag i] : 0 < 1 + (B i i).re)
  rw [Matrix.trace, Complex.re_sum]
  change _ ≤ 2 * ∑ i : ι, (B i i).re
  exact hlog.trans (mul_le_mul_of_nonneg_left hlogs (by norm_num))

theorem triangular_exceptional_count_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {B K : Matrix ι ι ℂ} (hB : B.PosSemidef) (hK : K.IsHermitian)
    (htri : (B + Complex.I • K).IsUpperTriangular) (hdiag : ∀ i, K i i = 0) :
    (↑((Finset.univ.filter (fun i : ι => 1 < |hK.eigenvalues i|)).card) : ℝ) *
      Real.log 2 ≤ 2 * B.trace.re := by
  let s := Finset.univ.filter (fun i : ι => 1 < |hK.eigenvalues i|)
  calc
    (s.card : ℝ) * Real.log 2 = ∑ _i ∈ s, Real.log 2 := by simp
    _ ≤ ∑ i ∈ s, Real.log (1 + (hK.eigenvalues i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hg : 1 < |hK.eigenvalues i| := (Finset.mem_filter.mp hi).2
      apply Real.log_le_log (by norm_num)
      nlinarith [sq_abs (hK.eigenvalues i)]
    _ ≤ ∑ i : ι, Real.log (1 + (hK.eigenvalues i) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      intro i _ _
      exact Real.log_nonneg (by nlinarith [sq_nonneg (hK.eigenvalues i)])
    _ ≤ 2 * B.trace.re := triangular_sum_log_le_trace hB hK htri hdiag

#print axioms triangular_sum_log_le_trace
#print axioms triangular_exceptional_count_le_trace

end NLA.Proofs.SP13

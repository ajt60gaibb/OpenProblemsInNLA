import NLA.Proofs.SP13.AccretiveDeterminant
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The finite exceptional-eigenvalue bound for the Hermitian conjugate of
a positive semidefinite matrix. -/

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace NLA.Proofs.SP13

private theorem norm_det_one_add_imag_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (c : ℝ) :
    ‖(1 + ((c : ℂ) * Complex.I) • K).det‖ ^ 2 = ∏ i : ι, (1 + (c * hK.eigenvalues i) ^ 2) := by
  rw [det_one_add_smul_of_isHermitian hK, norm_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  have h : ((c : ℂ) * Complex.I) * ↑(hK.eigenvalues i) =
      (↑(c * hK.eigenvalues i) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.sq_norm, ← Complex.ofReal_one, Complex.normSq_add_mul_I, one_pow]

/-- The log determinant bounds the number of eigenvalues of `K` outside
the unit interval when `B + iK` is upper triangular and `B` is positive
semidefinite. The zero diagonal normalizes the triangular conjugate. -/
theorem triangular_scaled_sum_log_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {B K : Matrix ι ι ℂ} (hB : B.PosSemidef) (hK : K.IsHermitian)
    (htri : (B + Complex.I • K).IsUpperTriangular) (hdiag : ∀ i, K i i = 0)
    (c : ℝ) (hc : 0 ≤ c) :
    ∑ i : ι, Real.log (1 + (c * hK.eigenvalues i) ^ 2) ≤ 2 * c * B.trace.re := by
  let L : Matrix ι ι ℂ := ((c : ℂ) * Complex.I) • K
  have hs : Lᴴ = -L := by
    unfold L
    rw [Matrix.conjTranspose_smul, hK, Complex.star_def, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul]
  have hadd : (L + Lᴴ).PosSemidef := by
    rw [hs, add_neg_cancel]
    exact Matrix.PosSemidef.zero
  have hinv : IsUnit (1 + L).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have h := one_le_norm_det_one_add_of_accretive hadd
    have h' : (1 : ℝ) ≤ 0 := by simpa [hzero] using h
    linarith
  have hH : (1 + L + (1 + L)ᴴ).PosSemidef := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hs]
    convert (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef).add
      Matrix.PosSemidef.one using 1
    abel
  have hcomparison := norm_det_le_norm_det_add_of_accretive hH hinv (hB.smul hc)
  have hEq : 1 + L + c • B = 1 + c • (B + Complex.I • K) := by
    rw [add_assoc, add_comm L, smul_add,
      RCLike.real_smul_eq_coe_smul (K := ℂ) c (Complex.I • K), smul_smul]
    rfl
  rw [hEq] at hcomparison
  have htri' : (1 + c • (B + Complex.I • K)).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.smul_apply]
    change c • ((B + Complex.I • K) i j) = 0
    rw [htri hij, smul_zero]
  have hBdiag (i : ι) : 0 ≤ (B i i).re := (Complex.nonneg_iff.mp hB.diag_nonneg).1
  have hnorm : ‖(1 + c • (B + Complex.I • K)).det‖ = ∏ i : ι, (1 + c * (B i i).re) := by
    rw [Matrix.det_of_isUpperTriangular htri', norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hreal : B i i = ((B i i).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).2.symm
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, hdiag, smul_zero,
      add_zero]
    conv_lhs => rw [hreal, Complex.real_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [mul_nonneg hc (hBdiag i)])]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcomparison 2
  change ‖(1 + ((c : ℂ) * Complex.I) • K).det‖ ^ 2 ≤ _ at hsq
  rw [norm_det_one_add_imag_sq hK c, hnorm] at hsq
  have hprod : 0 < ∏ i : ι, (1 + (c * hK.eigenvalues i) ^ 2) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have hlog := Real.log_le_log hprod hsq
  rw [Real.log_prod (fun i _ => by positivity), Real.log_pow,
    Real.log_prod (fun i _ => by linarith [mul_nonneg hc (hBdiag i)])] at hlog
  norm_cast at hlog
  have hlogs : ∑ i : ι, Real.log (1 + c * (B i i).re) ≤ ∑ i : ι, c * (B i i).re := by
    apply Finset.sum_le_sum
    intro i _
    simpa using Real.log_le_sub_one_of_pos
      (by linarith [mul_nonneg hc (hBdiag i)] : 0 < 1 + c * (B i i).re)
  rw [← Finset.mul_sum] at hlogs
  rw [Matrix.trace, Complex.re_sum, mul_assoc]
  exact hlog.trans (mul_le_mul_of_nonneg_left hlogs (by norm_num))

/-- The number of exceptional eigenvalues is inversely proportional to
the threshold, with the exact finite-size trace on the right. -/
theorem triangular_exceptional_count_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {B K : Matrix ι ι ℂ} (hB : B.PosSemidef) (hK : K.IsHermitian)
    (htri : (B + Complex.I • K).IsUpperTriangular) (hdiag : ∀ i, K i i = 0)
    {t : ℝ} (ht : 0 < t) :
    (↑((Finset.univ.filter (fun i : ι => t < |hK.eigenvalues i|)).card) : ℝ) *
      Real.log 2 ≤ 2 * t⁻¹ * B.trace.re := by
  let c := t⁻¹
  have hc : 0 < c := inv_pos.mpr ht
  let s := Finset.univ.filter (fun i : ι => t < |hK.eigenvalues i|)
  calc
    (s.card : ℝ) * Real.log 2 = ∑ _i ∈ s, Real.log 2 := by simp
    _ ≤ ∑ i ∈ s, Real.log (1 + (c * hK.eigenvalues i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hg : t < |hK.eigenvalues i| := (Finset.mem_filter.mp hi).2
      have hcg := mul_lt_mul_of_pos_left hg hc
      have hct : c * t = 1 := inv_mul_cancel₀ (ne_of_gt ht)
      rw [hct, ← abs_of_pos hc, ← abs_mul] at hcg
      apply Real.log_le_log (by norm_num)
      nlinarith [sq_abs (c * hK.eigenvalues i)]
    _ ≤ ∑ i : ι, Real.log (1 + (c * hK.eigenvalues i) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      intro i _ _
      exact Real.log_nonneg (by nlinarith [sq_nonneg (c * hK.eigenvalues i)])
    _ ≤ 2 * c * B.trace.re := triangular_scaled_sum_log_le_trace hB hK htri hdiag c hc.le

#print axioms triangular_scaled_sum_log_le_trace
#print axioms triangular_exceptional_count_le_trace

end NLA.Proofs.SP13

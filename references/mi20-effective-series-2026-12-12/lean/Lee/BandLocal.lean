import Lee.BandWindow
import Lee.BandSchur
import Lee.BandReindex

/-!
The trace loss under localization is bounded by the positive-part gradient
paired against an entrywise multiplier. Weighted quadratic estimates allow
both singular ambient scales and singular test matrices.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert
open NLA.MI20 Lee.Block Matrix Band
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem lost_entries {n l : ℕ} (φ : Fin l → Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    B - ∑ i, diagR (φ i) * B * diagR (φ i) =
      Matrix.of (fun b c => ((1 - ∑ i, φ i b * φ i c : ℝ) : ℂ) * B b c) := by
  ext b c
  simp only [Matrix.sub_apply, Matrix.sum_apply, diagR, mul_diagonal, diagonal_mul, Matrix.of_apply,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one,
    sub_mul, one_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- All correlation errors are measured relative to the ratio of two eigenvalues
of the positive diagonal matrix dominating both signs of the input. -/
theorem positive_band {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (n l : ℕ) {ε : ℝ} (he : 0 ≤ ε) : PosBand (Fin n) l p ε := by
  intro B t φ ht h1 h2 hb hφ hn hd W
  have hp0 := zero_lt_one.trans hp
  have hD := diag_nonneg ht
  have hτ : posTrace p B ≤ ∑ i, t i ^ p := by
    refine (pos_mono hb hD.isHermitian h1 hp).trans_eq ?_
    rw [pos_norm hD hp0, norm_pow hD hp0, trace_diag ht]
  obtain ⟨P,hP,_,hval,hself⟩ := positive_part hb hp
  let U := P ^ (p-1)
  have hu : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  let V := ∑ i, diagR (φ i) * B * diagR (φ i)
  let S := ∑ i, t i ^ p
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht _) _
  have herr : (U * (B-V)).trace.re ≤ ε * (S + S) := by
    unfold V
    rw [lost_entries]
    refine (band_schur hp hp' he ht h1 h2 hb hu.isHermitian
      (fun b c => 1-∑ i, φ i b * φ i c) ?_ hd).trans ?_
    · intro b c
      simp only [mul_comm]
    · exact mul_le_mul_of_nonneg_left
        (add_le_add_right (grad_budget ht hp hp' hP (hval.le.trans hτ)) _) he
  have hlo : (∑ i, posTrace p (W i * B * W i)) ≤ posTrace p B := window_upper hφ hn hp hb
  have hhi := window_lower hφ hn hp hb hu
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, show (U * B).trace.re = posTrace p B from hself] at herr
  rw [show U ^ (p/(p-1)) = P ^ p from gradient hp hP, hval] at hhi
  change p * (U * V).trace.re ≤ (∑ i, posTrace p (W i * B * W i)) + (p-1) * posTrace p B at hhi
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  change _ ≤ 4 * ε * S
  linarith only [hhi, mul_le_mul_of_nonneg_left herr hp0.le,
    mul_le_mul_of_nonneg_right hp'.le (mul_nonneg he hs)]

end Lee.Cert

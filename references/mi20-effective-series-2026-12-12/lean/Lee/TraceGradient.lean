import Lee.BlockDet
import Lee.Triangle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Taper
open NLA.MI20 NLA.MI20.Internal Lee.Block
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {p : ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}

private theorem spectral_power (ha : A.PosSemidef) (r : ℝ) :
    A ^ r = spectralFun ha.isHermitian (fun x => ((x ^ r : ℝ) : ℂ)) := by
  rw [CFC.rpow_eq_cfc_real ha.nonneg, ha.isHermitian.cfc_eq]
  rfl

private theorem gradient_self (hp : 1 < p) (ha : A.PosSemidef) :
    (Matrix.trace ((A ^ (p-1)) * A)).re = spectralSum (fun x => x ^ p) A := by
  rw [spectral_power ha, spectralSum_eq _ ha.isHermitian]
  conv_lhs => arg 1; arg 1; arg 2; rw [← spectralFun_id ha.isHermitian]
  rw [spectralFun_mul, trace_spectralFun, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  have h := Real.rpow_add_of_nonneg (ha.eigenvalues_nonneg i) (sub_nonneg.mpr hp.le)
    (show (0:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one, sub_add_cancel] at h
  exact h.symm

private theorem gradient_norm (ha : A.PosSemidef) {q : ℝ}
    (hq : 0 < q) (he : (p-1)*q = p) :
    schattenNorm q (A ^ (p-1)) ^ q = spectralSum (fun x => x ^ p) A := by
  have hn (i : Fin n) : 0 ≤ ha.isHermitian.eigenvalues i ^ (p-1) :=
    Real.rpow_nonneg (ha.eigenvalues_nonneg i) _
  have hs : 0 ≤ ∑ i, (ha.isHermitian.eigenvalues i ^ (p-1)) ^ q :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hn i) _
  rw [spectral_power ha, spectralSum_eq _ ha.isHermitian,
    schattenNorm_spectralFun_of_nonneg ha.isHermitian (fun x => x ^ (p-1)) hn,
    one_div, Real.rpow_inv_rpow hs hq.ne']
  exact Finset.sum_congr rfl fun i _ => by rw [← Real.rpow_mul (ha.eigenvalues_nonneg i), he]

/-- The trace power lies above the affine functional at A, including for singular A. -/
theorem tangent (hp : 1 < p) {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    spectralSum (fun x => x ^ p) A + p * (Matrix.trace ((A ^ (p-1)) * (B-A))).re ≤
      spectralSum (fun x => x ^ p) B := by
  let q := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ht : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    unfold q
    field_simp
    ring
  have hb' : schattenNorm p B ^ p = spectralSum (fun x => x ^ p) B := by
    have hn : 0 ≤ ∑ i, hb.isHermitian.eigenvalues i ^ p :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hb.eigenvalues_nonneg i) _
    rw [spectralSum_eq _ hb.isHermitian, schattenNorm_posSemidef hb, one_div,
      Real.rpow_inv_rpow hn hp0.ne']
  have hh := (Complex.re_le_norm _).trans
    (NLA.MI20.norm_trace_mul_le_schattenHolder (A ^ (p-1)) B hpq)
  have hy := hh.trans (Real.young_inequality_of_nonneg
    (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _) hpq.symm)
  rw [gradient_norm ha hpq.symm.pos (mul_div_cancel₀ _ ht.ne'), hb'] at hy
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, gradient_self hp ha]
  unfold q at hy
  rw [div_div_eq_mul_div, ← add_div, le_div_iff₀ hp0] at hy
  linarith

end Lee.Taper

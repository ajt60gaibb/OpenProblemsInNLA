import Lee.Direction
import Lee.TraceGradient

/-!
Comparison between the dyadic localization scale and the homogeneous
error scale in the trace extension problem.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert
open NLA.MI20 Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {p : ℝ} {X Y Z : Matrix (Fin n) (Fin n) ℂ}

private theorem spectral_psd (hp : 0 < p) (hy : Y.PosSemidef) :
    spectralSum (fun x => x ^ p) Y = schattenNorm p Y ^ p := by
  have hw := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hw2 := CFC.sqrt_mul_sqrt_self Y hy.nonneg
  simpa only [hw.eq, hw2] using Neutral.row_den hp (CFC.sqrt Y)

private theorem abs_split (hp : 0 < p) (h : X.IsHermitian) :
    posTrace p X + negTrace p X = schattenNorm p X ^ p := by
  have hn : 0 ≤ ∑ i, |h.eigenvalues i| ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [posTrace, negTrace, spectralSum_eq _ h, spectralSum_eq _ h, ← Finset.sum_add_distrib,
    ← Internal.schattenNorm_matrixAbs p X, Internal.matrixAbs_of_isHermitian h,
    Internal.schattenNorm_spectralFun_of_nonneg h (fun x => |x|) (fun _ => abs_nonneg _),
    one_div, Real.rpow_inv_rpow hn hp.ne']
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total 0 (h.eigenvalues i) with hi|hi
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), Real.zero_rpow hp.ne', add_zero,
      abs_of_nonneg hi]
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), Real.zero_rpow hp.ne', zero_add,
      abs_of_nonpos hi]

private theorem norm_mono (hp : 1 < p) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (h : (Y-X).PosSemidef) : schattenNorm p X ≤ schattenNorm p Y := by
  have hp0 := zero_lt_one.trans hp
  have ht := Taper.tangent hp hx hy
  have ha : (X ^ (p-1)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hn := mul_nonneg hp0.le (Internal.trace_mul_posSemidef_re_nonneg ha h)
  rw [spectral_psd hp0 hx, spectral_psd hp0 hy] at ht
  exact (Real.rpow_le_rpow_iff (Internal.schattenNorm_nonneg p X)
    (Internal.schattenNorm_nonneg p Y) hp0).mp ((le_add_of_nonneg_right hn).trans ht)

private theorem mean_norm (hp : 1 < p) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    2 * schattenNorm p (CFC.sqrt X * CFC.sqrt Y) ≤ schattenNorm p X + schattenNorm p Y := by
  let W := CFC.sqrt X * CFC.sqrt Y
  obtain ⟨U,hu⟩ := NLA.MI20.exists_unitary_mul_matrixAbs W
  let V := (U : Matrix (Fin n) (Fin n) ℂ)
  have hx' := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hy' := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hu' : Vᴴ * W = matrixAbs W := by
    conv_lhs => rw [hu]
    rw [← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, show star V * U.val = 1 from
      Unitary.coe_star_mul_self U, Matrix.one_mul]
  have hu'' := congrArg Matrix.conjTranspose hu'
  rw [conjTranspose_mul, conjTranspose_conjTranspose, (matrixAbs_posSemidef W).isHermitian.eq] at hu''
  have hs : (Vᴴ * X * V + Y - (2:ℝ) • matrixAbs W).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt X * V - CFC.sqrt Y)
    have h1 : (CFC.sqrt X * V)ᴴ * (CFC.sqrt X * V) = Vᴴ * X * V := by
      rw [conjTranspose_mul, hx'.eq, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ,
        CFC.sqrt_mul_sqrt_self X hx.nonneg]
    have h2 : (CFC.sqrt X * V)ᴴ * CFC.sqrt Y = matrixAbs W := by
      rw [conjTranspose_mul, hx'.eq, Matrix.mul_assoc]
      exact hu'
    have h3 : (CFC.sqrt Y)ᴴ * (CFC.sqrt X * V) = matrixAbs W := by
      rw [← Matrix.mul_assoc, ← hx'.eq, ← Matrix.conjTranspose_mul]
      exact hu''
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2, h3, hy'.eq,
      CFC.sqrt_mul_sqrt_self Y hy.nonneg] at hh
    rw [two_smul, show Vᴴ*X*V + Y - (matrixAbs W + matrixAbs W) =
      Vᴴ*X*V - matrixAbs W - (matrixAbs W-Y) by abel]
    exact hh
  have ht := (norm_mono hp ((matrixAbs_posSemidef W).smul (by norm_num : (0:ℝ) ≤ 2))
    ((hx.conjTranspose_mul_mul_same V).add hy) hs).trans (schatten_triangle hp _ _)
  rw [schattenNorm_smul_nonneg (zero_lt_one.trans hp) (by norm_num : (0:ℝ) ≤ 2),
    Internal.schattenNorm_matrixAbs, show Vᴴ * X * V = (↑(star U) * X) * U.val from rfl,
    Internal.schattenNorm_mul_unitary, Internal.schattenNorm_unitary_mul] at ht
  exact ht

private theorem scalar_estimate (hp : 1 < p) (hp' : p < 2)
    {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : x ≤ a + 3/2*b) : x ^ p ≤ 5 * (a^p + b^p) := by
  have hc := (convexOn_rpow hp.le).2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from hb) (show (0:ℝ) ≤ 2/5 by norm_num)
    (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  have h2 : (5/2:ℝ)^p ≤ (5/2:ℝ)^(2:ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; exact hp'.le)
  calc
    _ ≤ ((5/2)*(2/5*a + 3/5*b)) ^ p :=
      Real.rpow_le_rpow hx (by linarith) (zero_lt_one.trans hp).le
    _ = (5/2:ℝ)^p * (2/5*a + 3/5*b)^p :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (5/2:ℝ)^(2:ℕ) * (2/5 * a^p + 3/5 * b^p) :=
      mul_le_mul h2 hc (by positivity) (by norm_num)
    _ ≤ _ := by linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p]

/-- The block scale costs at most five times the trace scale in the extension estimate. -/
theorem scale_control (hp : 1 < p) (hp' : p < 2)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (_hz : Z.PosSemidef)
    (he : schattenNorm p Z ^ p = fidelityPower p X Y) :
    schattenNorm p (matrixAbs (X-Y) + Z) ^ p ≤
      5 * (spectralSum (fun x => x ^ p) Y + posTrace p (X-Y) + negTrace p (X-Y)) := by
  have hp0 := zero_lt_one.trans hp
  have hhX := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hhY := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hf := Neutral.row_fidelity hp0 (CFC.sqrt X) (CFC.sqrt Y)
  rw [hhX.eq, hhY.eq, CFC.sqrt_mul_sqrt_self X hx.nonneg,
    CFC.sqrt_mul_sqrt_self Y hy.nonneg] at hf
  have hz : schattenNorm p Z ≤ schattenNorm p (CFC.sqrt X * CFC.sqrt Y) :=
    (Real.rpow_le_rpow_iff (Internal.schattenNorm_nonneg _ _)
      (Internal.schattenNorm_nonneg _ _) hp0).mp (he.trans hf).le
  rw [add_assoc, abs_split hp0 (hx.isHermitian.sub hy.isHermitian), spectral_psd hp0 hy]
  refine scalar_estimate hp hp' (Internal.schattenNorm_nonneg _ _) (Internal.schattenNorm_nonneg _ _)
    (Internal.schattenNorm_nonneg _ _) ?_
  have h1 := schatten_triangle hp (matrixAbs (X-Y)) Z
  rw [Internal.schattenNorm_matrixAbs] at h1
  have h2 := schatten_triangle hp (X-Y) Y
  rw [sub_add_cancel] at h2
  linarith [mean_norm hp hx hy]

end Lee.Cert

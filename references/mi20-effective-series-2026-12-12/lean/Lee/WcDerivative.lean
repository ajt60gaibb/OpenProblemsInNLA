import Lee.WaDefs
import Lee.WcRadial
import Lee.WcRatio
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! Tangential derivatives of the cutoff in the two affine coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ContDiff

private def ratio (v : V) := v.2 / v.1
private def radial (c : ℂ → ℂ) : V → ℂ := c ∘ ratio
def radialPair (c : ℂ → ℂ) : F := (radial c ∘ Prod.fst) * (radial c ∘ Prod.snd)

variable {c : ℂ → ℂ} {s : ℝ} {w : V} {z : X} {H : ℕ}

private theorem ratio_smooth (hw : w.1 ≠ 0) : ContDiffAt ℂ ∞ ratio w :=
  contDiffAt_snd.div contDiffAt_fst hw

theorem chart_smooth (hz : base z ≠ 0) : ContDiffAt ℂ ∞ chart z := by
  have hx : z.1.1 ≠ 0 := left_ne_zero_of_mul hz
  have hy : z.2.1 ≠ 0 := right_ne_zero_of_mul hz
  exact ((ratio_smooth hx).comp z contDiffAt_fst).prodMk ((ratio_smooth hy).comp z contDiffAt_snd)

private theorem radial_smooth (hc : ContDiff ℝ ∞ c) (hw : w.1 ≠ 0) :
    ContDiffAt ℝ ∞ (radial c) w :=
  hc.contDiffAt.comp w ((ratio_smooth hw).restrict_scalars ℝ)

theorem radialPair_smooth (hc : ContDiff ℝ ∞ c) (hz : base z ≠ 0) :
    ContDiffAt ℝ ∞ (radialPair c) z := by
  have hx : z.1.1 ≠ 0 := left_ne_zero_of_mul hz
  have hy : z.2.1 ≠ 0 := right_ne_zero_of_mul hz
  exact ((radial_smooth hc hx).comp z contDiffAt_fst).mul
    ((radial_smooth hc hy).comp z contDiffAt_snd)

private theorem radial_deriv (hc : ContDiff ℝ ∞ c) (hw : w.1 ≠ 0) (v : V) :
    fderiv ℝ (radial c) w v = fderiv ℝ c (ratio w) (fderiv ℝ ratio w v) := by
  rw [radial, fderiv_comp _ (hc.differentiable (by simp) _)
    (((ratio_smooth hw).restrict_scalars ℝ).differentiableAt (by simp))]
  rfl

private theorem radialPair_deriv (hc : ContDiff ℝ ∞ c) (hz : base z ≠ 0) (v : X) :
    fderiv ℝ (radialPair c) z v =
      radial c z.1 * fderiv ℝ (radial c) z.2 v.2 +
      radial c z.2 * fderiv ℝ (radial c) z.1 v.1 := by
  have hx : z.1.1 ≠ 0 := left_ne_zero_of_mul hz
  have hy : z.2.1 ≠ 0 := right_ne_zero_of_mul hz
  have h₁ := (radial_smooth hc hx).differentiableAt (by simp)
  have h₂ := (radial_smooth hc hy).differentiableAt (by simp)
  rw [radialPair, fderiv_mul (h₁.comp z differentiableAt_fst) (h₂.comp z differentiableAt_snd),
    fderiv_comp _ h₁ differentiableAt_fst, fderiv_comp _ h₂ differentiableAt_snd, fderiv_fst,
    fderiv_snd]
  rfl

theorem radialPair_L_zero (hs : 0 < pad H) (hc : ContDiff ℝ ∞ c)
    (h1 : ∀ t, ‖t‖ ≤ 1 + pad H → c t = 1) (hz : innerPatch H z) (i : Bool) :
    L i (radialPair c) z = 0 := by
  have hx : z.1.1 ≠ 0 := left_ne_zero_of_mul hz.1
  have hy : z.2.1 ≠ 0 := right_ne_zero_of_mul hz.1
  have h₁ : fderiv ℝ c (ratio z.1) = 0 := Lee.Wt.fderiv_zero_constant hs hc h1 hz.2.1
  have h₂ : fderiv ℝ c (ratio z.2) = 0 := Lee.Wt.fderiv_zero_constant hs hc h1 hz.2.2
  simp [L, radialPair_deriv hc hz.1, radial_deriv hc hx, radial_deriv hc hy, h₁, h₂]

private theorem radial_bound (hs : 0 < s) (hc : ContDiff ℝ ∞ c)
    (hd : ∀ t, ‖fderiv ℝ c t‖ ≤ 2 / s) (hw : ‖w.1‖^2+‖w.2‖^2=1)
    (hn : w.1 ≠ 0) (hr : ‖ratio w‖ ≤ 3/2) (a : ℂ) (ha : ‖a‖ = 1) :
    ‖fderiv ℝ (radial c) w (a • J w)‖ ≤ 10 / s := by
  rw [radial_deriv hc hn]
  have hv : ‖a • J w‖ ≤ 1 := by rw [norm_smul, ha, one_mul]; exact J_norm_le hw
  refine ((fderiv ℝ c (ratio w)).le_of_opNorm_le (hd _) _).trans ?_
  calc
    _ ≤ 2 / s * 5 := mul_le_mul_of_nonneg_left (ratio_bound hw hn hr _ hv) (by positivity)
    _ = _ := by ring

private theorem radialPair_bound (hs : 0 < pad H) (hR : R H ≤ 3/2)
    (hc : ContDiff ℝ ∞ c) (hb : ∀ t, ‖c t‖ ≤ 1)
    (hd : ∀ t, ‖fderiv ℝ c t‖ ≤ 2 / pad H) (hz : z ∈ U) (hp : patch H z)
    (i : Bool) (a : ℂ) (ha : ‖a‖ = 1) :
    ‖fderiv ℝ (radialPair c) z (a • T i z)‖ ≤ 10 / pad H := by
  rw [radialPair_deriv hc hp.1]
  cases i
  · simp only [T, Bool.false_eq_true, ite_false, Prod.smul_snd, Prod.smul_fst, smul_zero,
      map_zero, mul_zero, zero_add, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans
      (radial_bound hs hc hd hz.1 (left_ne_zero_of_mul hp.1) (hp.2.1.trans hR) a ha)
  · simp only [T, ite_true, Prod.smul_snd, Prod.smul_fst, smul_zero, map_zero, mul_zero,
      add_zero, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans
      (radial_bound hs hc hd hz.2 (right_ne_zero_of_mul hp.1) (hp.2.2.trans hR) a ha)

theorem radialPair_L_bound (hs : 0 < pad H) (hR : R H ≤ 3/2)
    (hc : ContDiff ℝ ∞ c) (hb : ∀ t, ‖c t‖ ≤ 1)
    (hd : ∀ t, ‖fderiv ℝ c t‖ ≤ 2 / pad H) (hz : z ∈ U) (hp : patch H z)
    (i : Bool) :
    ‖L i (radialPair c) z‖ ≤ 10 / pad H := by
  have h := radialPair_bound hs hR hc hb hd hz hp i
  have hx := h 1 norm_one
  rw [one_smul] at hx
  rw [L, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  linarith only [hx, h I norm_I]

end Lee.Phase.Wt

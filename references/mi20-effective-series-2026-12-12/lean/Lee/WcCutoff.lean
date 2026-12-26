import Lee.WaNumeric
import Lee.WcDerivative
import Lee.WcSupport
import Lee.WtDiff

/-!
The homogeneous lift of an analytic function times a radial cutoff in each
affine coordinate. Its only antiholomorphic derivatives come from the cutoff.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Filter Topology
open scoped ContDiff

variable {H : ℕ} {f : ℂ × ℂ → ℂ} {c : ℂ → ℂ} {z : X}

private theorem radius_chart_le (hH : 4 ≤ H) : R H ≤ 3/2 := by
  have hh : (4 : ℝ) ≤ H := by exact_mod_cast hH
  have hs : pad H ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [R]
  linarith

theorem liftFn_smooth (n : ℕ) (hf : AnalyticOnNhd ℂ f (ClosedBi H)) (hp : patch H z) :
    ContDiffAt ℂ ∞ (liftFn n f) z := by
  have hb : ContDiffAt ℂ ∞ (fun w => base w ^ n) z := by unfold base; fun_prop
  exact hb.mul ((hf _ hp.2).contDiffAt.comp z (chart_smooth hp.1))

private theorem cut_on_chart (n : ℕ) (f : ℂ × ℂ → ℂ) (c : ℂ → ℂ) (hz : base z ≠ 0) :
    cut n f c =ᶠ[𝓝 z] liftFn n f * radialPair c := by
  have hb : Continuous base := by unfold base; fun_prop
  filter_upwards [hb.continuousAt.eventually_ne hz] with w hw
  exact ite_eq_right hw

private theorem cut_smooth (n : ℕ) (hf : AnalyticOnNhd ℂ f (ClosedBi H))
    (hc : ContDiff ℝ ∞ c) (hs : ∀ t, 1 + 2 * pad H ≤ ‖t‖ → c t = 0) :
    Smooth (cut n f c) := by
  intro z hz
  by_cases hp : patch H z
  · have h₁ := (liftFn_smooth n hf hp).restrict_scalars ℝ
    exact (h₁.mul (radialPair_smooth hc hp.1)).congr_of_eventuallyEq
      (cut_on_chart n f c hp.1)
  · exact contDiffAt_const.congr_of_eventuallyEq (cut_zero n f hs hz hp)

private theorem local_L_eq {u v : F} (h : u =ᶠ[𝓝 z] v) (i : Bool) :
    L i u z = L i v z := by
  rw [L, L, h.fderiv_eq]

private theorem cut_L (n : ℕ) (hf : AnalyticOnNhd ℂ f (ClosedBi H))
    (hc : ContDiff ℝ ∞ c) (hp : patch H z) (i : Bool) :
    L i (cut n f c) z = liftFn n f z * L i (radialPair c) z := by
  have hd := (liftFn_smooth n hf hp).differentiableAt (by simp)
  have he := (radialPair_smooth hc hp.1).differentiableAt (by simp)
  rw [local_L_eq (cut_on_chart n f c hp.1), L_mul_at i (hd.restrictScalars ℝ) he,
    L_holo i hd, zero_mul, zero_add]

/-- A smooth equivariant section equal to the lift on the inner patch.
The derivatives are supported in the transition region and bounded uniformly. -/
theorem cutoff {H : ℕ} (hH : 4 ≤ H) {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ClosedBi H)) :
    ∃ u : F, Smooth u ∧ Equiv (deg H) u ∧
      (∀ z ∈ U, innerPatch H z → u z = liftFn (deg H) f z) ∧
      (∀ i : Bool, ∀ z ∈ U, L i u z ≠ 0 → patch H z ∧ ¬innerPatch H z ∧
        ‖L i u z‖ ≤ 10 / pad H * ‖liftFn (deg H) f z‖) := by
  have hs := pad_pos hH
  obtain ⟨c, hc, hb, h1, h0, hd⟩ := Lee.Wt.smooth_radial hs
  refine ⟨cut (deg H) f c, cut_smooth _ hf hc h0, cut_equiv _ _ _, ?_, ?_⟩
  · intro z _ hz
    rw [cut, ite_eq_right hz.1, h1 _ hz.2.1, h1 _ hz.2.2, one_mul, mul_one]
  · intro i z hz hn
    have hp : patch H z := by
      by_contra h
      apply hn
      rw [local_L_eq (cut_zero (deg H) f h0 hz h)]
      exact L_holo i (differentiableAt_const 0)
    refine ⟨hp, ?_, ?_⟩
    · intro hi
      apply hn
      rw [cut_L _ hf hc hp, radialPair_L_zero hs hc h1 hi, mul_zero]
    · rw [cut_L _ hf hc hp, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (radialPair_L_bound hs (radius_chart_le hH) hc hb hd hz hp i) (norm_nonneg _)

end Lee.Phase.Wt

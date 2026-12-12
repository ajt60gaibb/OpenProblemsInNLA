import Lee.WcStep
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
A smooth radial cutoff on the complex plane. It is constant near the
origin, so no regularity of the norm at zero is needed. The derivative
bound follows from the mean value theorem and reverse triangle inequality.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Wt
open scoped ContDiff

theorem smooth_radial_of_step {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hr : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (hleft : ∀ t, t ≤ 0 → f t = 1) (hright : ∀ t, 1 ≤ t → f t = 0)
    (hd : ∀ t, ‖deriv f t‖ ≤ 2) :
    ∃ c : ℂ → ℂ, ContDiff ℝ ∞ c ∧ (∀ t, ‖c t‖ ≤ 1) ∧
      (∀ t, ‖t‖ ≤ 1+s → c t = 1) ∧ (∀ t, 1+2*s ≤ ‖t‖ → c t = 0) ∧
      ∀ t, ‖fderiv ℝ c t‖ ≤ 2 / s := by
  let u := fun z : ℂ => (‖z‖ - (1+s))/s
  let c := fun z => (f (u z) : ℂ)
  have hc : ∀ z, ‖z‖ ≤ 1+s → c z = 1 := by
    intro z hz
    have hu : u z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hs.le
    exact (congrArg Complex.ofReal (hleft _ hu)).trans Complex.ofReal_one
  refine ⟨c, contDiff_iff_contDiffAt.mpr ?_, ?_, hc, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      apply Metric.eventually_nhds_iff.mpr
      refine ⟨1+s, by linarith, fun t ht => hc _ ?_⟩
      rw [dist_zero_right] at ht
      exact ht.le
    · have hu : ContDiffAt ℝ ∞ u z :=
        ((contDiffAt_norm ℝ hz).sub contDiffAt_const).div_const s
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (hf.contDiffAt.comp z hu)
  · intro z
    simpa only [c, Complex.norm_real, Real.norm_of_nonneg (hr _).1] using (hr (u z)).2
  · intro z hz
    have hu : 1 ≤ u z := (le_div_iff₀ hs).mpr (by linarith)
    exact (congrArg Complex.ofReal (hright _ hu)).trans Complex.ofReal_zero
  · intro z
    have hlip (x y : ℝ) : ‖f x - f y‖ ≤ 2 * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun a _ => hf.differentiable (by simp) a)
        (fun a _ => hd a) (convex_univ) (Set.mem_univ y) (Set.mem_univ x)
    refine norm_fderiv_le_of_lip' ℝ (by positivity) (Filter.Eventually.of_forall ?_)
    intro w
    change ‖(f (u w) : ℂ) - (f (u z) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real]
    apply (hlip _ _).trans
    have hu : u w - u z = (‖w‖ - ‖z‖) / s := by
      unfold u
      rw [← sub_div, sub_sub_sub_cancel_right]
    rw [hu, Real.norm_eq_abs, abs_div, abs_of_pos hs, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w z) (by norm_num)) hs.le

theorem smooth_radial {s : ℝ} (hs : 0 < s) :
    ∃ c : ℂ → ℂ, ContDiff ℝ ∞ c ∧ (∀ t, ‖c t‖ ≤ 1) ∧
      (∀ t, ‖t‖ ≤ 1+s → c t = 1) ∧ (∀ t, 1+2*s ≤ ‖t‖ → c t = 0) ∧
      ∀ t, ‖fderiv ℝ c t‖ ≤ 2 / s := by
  obtain ⟨f, hf, hr, hleft, hright, hd⟩ := smooth_step
  exact smooth_radial_of_step hs hf hr hleft hright hd

/-- The derivative vanishes also on the boundary of the constant region. -/
theorem fderiv_zero_constant {s : ℝ} (hs : 0 < s) {c : ℂ → ℂ}
    (hc : ContDiff ℝ ∞ c) (h1 : ∀ t, ‖t‖ ≤ 1+s → c t = 1)
    {t : ℂ} (ht : ‖t‖ ≤ 1+s) : fderiv ℝ c t = 0 := by
  have he : Set.EqOn (fderiv ℝ c) (fun _ => 0) (Metric.ball 0 (1+s)) := by
    intro x hx
    have hl : c =ᶠ[nhds x] Function.const ℂ (1 : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact h1 _ hy.le
    rw [hl.fderiv_eq, fderiv_const]
    rfl
  apply he.closure (hc.continuous_fderiv (by simp)) continuous_const
  rwa [closure_ball _ (show 1+s ≠ 0 by linarith), Metric.mem_closedBall, dist_zero_right]

end Lee.Wt

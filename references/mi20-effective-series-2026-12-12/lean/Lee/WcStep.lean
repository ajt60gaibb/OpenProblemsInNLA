import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! A smooth cutoff obtained by averaging a transition over an interval of length one. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.Wt
open scoped ContDiff
open Real intervalIntegral

/-- Smooth cutoff on the unit interval with a uniform derivative bound. -/
theorem smooth_step : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
    (∀ t, t ≤ 0 → f t = 1) ∧ (∀ t, 1 ≤ t → f t = 0) ∧ ∀ t, ‖deriv f t‖ ≤ 2 := by
  let F : ℝ → ℝ := fun t => ∫ x in (0:ℝ)..t, smoothTransition x
  have hc := smoothTransition.continuous
  have hF (t : ℝ) : HasDerivAt F (smoothTransition t) t :=
    integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let f : ℝ → ℝ := fun t => 1 - (F (2*t) - F (2*t-1))
  have feq (t : ℝ) : f t = 1 - ∫ x in (2*t-1)..(2*t), smoothTransition x := by
    unfold f F
    rw [integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have df (t : ℝ) : HasDerivAt f
      (-(smoothTransition (2*t)*2 - smoothTransition (2*t-1)*2)) t := by
    have d : HasDerivAt (fun t : ℝ => 2*t) 2 t := hasDerivAt_const_mul _
    have d' : HasDerivAt (fun t : ℝ => 2*t-1) 2 t := d.sub_const 1
    have d₁ := (hF (2*t)).comp_of_eq t d rfl
    have d₂ := (hF (2*t-1)).comp_of_eq t d' rfl
    exact (d₁.sub d₂).const_sub 1
  have ht (t : ℝ) : 2*t-1 ≤ 2*t := sub_le_self _ zero_le_one
  have h1 (t : ℝ) : (∫ _ in (2*t-1)..(2*t), (1:ℝ)) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, sub_sub_cancel]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (df t).differentiableAt, ?_⟩
    rw [show deriv f = fun t => -(smoothTransition (2*t)*2 - smoothTransition (2*t-1)*2)
      from funext fun t => (df t).deriv]
    have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    fun_prop
  · intro t
    rw [feq, sub_nonneg]
    constructor
    · exact (integral_mono_on (ht t) (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun x _ => smoothTransition.le_one x)).trans
        (h1 t).le
    · exact sub_le_self _ (integral_nonneg_of_forall (ht t) smoothTransition.nonneg)
  · intro t h
    have h0 : (∫ x in (2*t-1)..(2*t), smoothTransition x) =
        ∫ _ in (2*t-1)..(2*t), (0:ℝ) :=
      integral_congr_Ioo_of_le (ht t) fun _ hx =>
        smoothTransition.zero_of_nonpos (by linarith [hx.2])
    rw [feq, h0, integral_const, smul_zero, sub_zero]
  · intro t h
    have he : (∫ x in (2*t-1)..(2*t), smoothTransition x) =
        ∫ _ in (2*t-1)..(2*t), (1:ℝ) :=
      integral_congr_Ioo_of_le (ht t) fun _ hx =>
        smoothTransition.one_of_one_le (by linarith [hx.1])
    rw [feq, he, h1, sub_self]
  · intro t
    rw [(df t).deriv, Real.norm_eq_abs, abs_neg, abs_le]
    constructor <;> linarith [smoothTransition.nonneg (2*t), smoothTransition.nonneg (2*t-1),
      smoothTransition.le_one (2*t), smoothTransition.le_one (2*t-1)]

end Lee.Wt

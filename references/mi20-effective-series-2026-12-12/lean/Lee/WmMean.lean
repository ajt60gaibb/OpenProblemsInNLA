import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
Square submean estimate on a product of two circles. Apply the holomorphic
mean value theorem to the complex square, then take the norm of the
integral over the product. Both radii are allowed to vanish.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Set Real Metric

private theorem mean_sq (g : ℂ → ℂ) {u : ℂ}
    (h : DifferentiableOn ℂ g (closedBall 0 ‖u‖)) :
    (∫ t in (0:ℝ)..2*π, (g (circleMap 0 1 t * u))^2) = (2*π) • (g 0)^2 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => g (z * u))
      (closedBall 0 |(1 : ℝ)|) := by
    refine h.comp (f := fun z => z * u) (by fun_prop) ?_
    intro z hz
    simp only [mem_closedBall, dist_zero_right, abs_one] at hz
    rw [mem_closedBall, dist_zero_right, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  have he := ((hd.pow 2).diffContOnCl_ball (c := 0) (R := |(1 : ℝ)|)
    (Set.Subset.rfl)).circleAverage (R := 1)
  simp only [Real.circleAverage_def, Pi.pow_apply, zero_mul] at he
  rw [← he, smul_inv_smul₀ (by positivity : 2*π ≠ 0)]

theorem two_mean (f : ℂ → ℂ → ℂ) {u v : ℂ}
    (ha : ∀ y : ℂ, ‖y‖ ≤ ‖v‖ → DifferentiableOn ℂ (fun z => f z y) (closedBall 0 ‖u‖))
    (hb : DifferentiableOn ℂ (f 0) (closedBall 0 ‖v‖))
    (hc : Continuous (fun t : ℝ × ℝ => f (circleMap 0 1 t.1 * u) (circleMap 0 1 t.2 * v))) :
    (2*π)^2 * ‖f 0 0‖^2 ≤ ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π,
      ‖f (circleMap 0 1 t * u) (circleMap 0 1 s * v)‖^2 := by
  have hp : (0 : ℝ) ≤ 2*π := by positivity
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  let F : ℝ × ℝ → ℂ := fun t => (f (circleMap 0 1 t.1 * u) (circleMap 0 1 t.2 * v))^2
  have hF : Integrable F (μ.prod μ) := by
    have hcF : Continuous F := hc.pow 2
    unfold μ
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
    exact (hcF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have he : (∫ x, F x ∂μ.prod μ) = (2*π)^2 • (f 0 0)^2 := by
    rw [integral_prod_symm F hF]
    have hi (s : ℝ) : (∫ t, F (t,s) ∂μ) = (2*π) • (f 0 (circleMap 0 1 s * v))^2 := by
      unfold μ F
      rw [← intervalIntegral.integral_of_le hp]
      exact mean_sq (fun z => f z (circleMap 0 1 s * v)) (u := u)
        (ha (circleMap 0 1 s * v) (by rw [norm_mul, norm_circleMap_zero, abs_one, one_mul]))
    simp_rw [hi]
    rw [integral_smul, pow_two (2*π), mul_smul (2*π) (2*π)]
    unfold μ
    rw [← intervalIntegral.integral_of_le hp, mean_sq (f 0) (u := v) hb]
  have hi := norm_integral_le_integral_norm F (μ := μ.prod μ)
  rw [he, norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_pow,
    integral_prod _ hF.norm] at hi
  simp only [μ, F, norm_pow] at hi
  simp only [intervalIntegral.integral_of_le hp]
  exact hi

end Lee.Phase.Wt

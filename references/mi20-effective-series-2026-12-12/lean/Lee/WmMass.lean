import Lee.WmBase
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
A quantitative lower bound for the mass in a projective chart.
The inverse image of a cap under radial projection contains a translated
closed ball in the ambient product norm. Its relative volume scales as
the fourth power of its radius.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory

private theorem cap_ball {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    Metric.closedBall ((1/2, 0) : V) (r/16) ⊆
      (normalize ⁻¹' {z : V | ‖z.2‖ ≤ r * ‖z.1‖}) ∩ ball := by
  intro z hz
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hz
  have h₁ : ‖z.1 - (1/2 : ℂ)‖ ≤ r/16 := by
    rw [← dist_eq_norm]
    exact hz.1
  have h₂ : ‖z.2‖ ≤ r/16 := by simpa only [dist_zero_right] using hz.2
  have h₃ := (abs_norm_sub_norm_le z.1 (1/2 : ℂ)).trans h₁
  rw [abs_le] at h₃
  norm_num at h₃
  constructor
  · have hc : ‖z.2‖ ≤ r * ‖z.1‖ := by
      exact h₂.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by linarith) hr.le)
    change ‖(normalize z).2‖ ≤ r * ‖(normalize z).1‖
    simp only [normalize, Prod.smul_snd, Prod.smul_fst, norm_smul]
    rw [mul_left_comm r]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  · change ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 1
    have hu : ‖z.1‖ ≤ 9/16 := by linarith
    have hv : ‖z.2‖ ≤ 1/16 := by linarith
    nlinarith [norm_nonneg z.1, norm_nonneg z.2]

theorem cap_meas (r : ℝ) :
    MeasurableSet {z : V | ‖z.2‖ ≤ r * ‖z.1‖} :=
  measurableSet_le continuous_snd.norm.measurable
    (continuous_const.mul continuous_fst.norm).measurable

theorem cap_mass {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (r/16)^4 ≤ μ₀.real {z : V | ‖z.2‖ ≤ r * ‖z.1‖} := by
  let C := {z : V | ‖z.2‖ ≤ r * ‖z.1‖}
  have hm : MeasurableSet C := cap_meas r
  have hv : 0 < volume.real ball := ENNReal.toReal_pos vol_pos.ne' vol_lt.ne
  change _ ≤ μ₀.real C
  rw [measureReal_def, μ₀, smul_apply, smul_eq_mul, Measure.map_apply normalize_meas hm,
      Measure.restrict_apply (normalize_meas hm), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change _ ≤ (volume.real ball)⁻¹ * volume.real (normalize ⁻¹' C ∩ ball)
  rw [← div_eq_inv_mul, le_div_iff₀ hv]
  calc
    _ ≤ (r/16)^4 * volume.real (Metric.closedBall (0 : V) 1) :=
      mul_le_mul_of_nonneg_left (measureReal_mono ball_subset measure_closedBall_lt_top.ne)
        (by positivity)
    _ = volume.real (Metric.closedBall ((1/2, 0) : V) (r/16)) := by
      rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall' volume _ (by positivity : 0 ≤ r/16),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Module.finrank_prod,
        Complex.finrank_real_complex]
    _ ≤ _ := measureReal_mono (cap_ball hr hr')
      ((measure_mono Set.inter_subset_right).trans_lt vol_lt).ne

theorem cap_mass_prod {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (r/16)^8 ≤ spherePair.real
      ({z : V | ‖z.2‖ ≤ r * ‖z.1‖} ×ˢ {z : V | ‖z.2‖ ≤ r * ‖z.1‖}) := by
  rw [show 8 = (4*2 : ℕ) by decide, pow_mul, spherePair, measureReal_prod_prod, ← sq]
  exact pow_le_pow_left₀ (by positivity) (cap_mass hr hr') 2

end Lee.Phase.Wt

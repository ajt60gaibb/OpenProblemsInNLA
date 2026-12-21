import Lee.WmDefs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The normalized restriction of volume to a real four-ball. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory

instance : Measure.IsAddHaarMeasure (volume : Measure V) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℂ).prod (volume : Measure ℂ))
  infer_instance

theorem ballWeight_cont : Continuous ballWeight := by unfold ballWeight; fun_prop

theorem normalize_meas : Measurable normalize :=
  ((ballWeight_cont.sqrt.measurable).inv).smul measurable_id

theorem ball_meas : MeasurableSet ball :=
  (isClosed_le ballWeight_cont continuous_const).measurableSet

theorem ball_subset : ball ⊆ Metric.closedBall 0 1 := by
  intro z hz
  change ‖z.1‖^2 + ‖z.2‖^2 ≤ 1 at hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

theorem vol_pos : 0 < volume ball := by
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : V)
    (show (0:ℝ) < 1/2 by norm_num)) (measure_mono ?_)
  intro z hz
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hz
  change ‖z.1‖^2 + ‖z.2‖^2 ≤ 1
  nlinarith [norm_nonneg z.1, norm_nonneg z.2]

theorem vol_lt : volume ball < ⊤ :=
  (measure_mono ball_subset).trans_lt measure_closedBall_lt_top

instance : IsProbabilityMeasure μ₀ := by
  constructor
  rw [μ₀, smul_apply, smul_eq_mul, Measure.map_apply normalize_meas
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel vol_pos.ne' vol_lt.ne

instance : IsProbabilityMeasure spherePair := by
  unfold spherePair
  infer_instance

end Lee.Phase.Wt

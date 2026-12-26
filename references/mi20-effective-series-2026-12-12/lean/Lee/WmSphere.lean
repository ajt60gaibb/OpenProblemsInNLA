import Lee.WmLinear
import Lee.WmRot
import Lee.WtCompact

/-! The two independent sphere variables and their centered charts. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory

private theorem unit_normalize {z : V} (hz : z ≠ 0) : ballWeight (normalize z) = 1 := by
  have hw : 0 < ballWeight z := by
    unfold ballWeight
    by_cases h : z.1 = 0
    · have h' : z.2 ≠ 0 := fun h' => hz (Prod.ext h h')
      positivity
    · positivity
  unfold ballWeight at hw
  simp only [ballWeight, normalize, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hw)), mul_pow, inv_pow,
    Real.sq_sqrt hw.le]
  rw [← mul_add]
  exact inv_mul_cancel₀ hw.ne'

private theorem on_sphere : ∀ᵐ z ∂μ₀, ballWeight z = 1 := by
  have h : ∀ᵐ z ∂(volume.restrict ball).map normalize, ballWeight z = 1 := by
    rw [ae_map_iff normalize_meas.aemeasurable
      (isClosed_eq ballWeight_cont continuous_const).measurableSet]
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : V))] with z hz
    exact unit_normalize hz
  rw [ae_iff] at h ⊢
  rw [μ₀, smul_apply, h, smul_zero]

theorem spherePair_mem : ∀ᵐ z ∂spherePair, z ∈ U := by
  rw [spherePair, Measure.ae_prod_mem_iff_ae_ae_mem compact_U.measurableSet]
  filter_upwards [on_sphere] with x hx
  filter_upwards [on_sphere] with y hy
  exact ⟨hx,hy⟩

theorem spherePair_inv : Invariant spherePair := by
  intro i a ha t
  have h := (turn_preserves a ha t).measurePreserving
  cases i
  · exact h.prod (MeasurePreserving.id μ₀)
  · exact (MeasurePreserving.id μ₀).prod h

def sweep (a b : ℂ) (t s : ℝ) (z : X) : X :=
  (center a (diag (circleMap 0 1 t) z.1), center b (diag (circleMap 0 1 s) z.2))

theorem sweep_cont (a b : ℂ) :
    Continuous (fun p : ℝ × ℝ × X => sweep a b p.1 p.2.1 p.2.2) := by
  have hm := continuous_circleMap 0 1
  unfold sweep center diag
  fun_prop

theorem sweep_pres {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (t s : ℝ) :
    MeasurePreserving (sweep a b t s) spherePair spherePair := by
  have h (u : ℝ) := (diag_preserves (circleMap 0 1 u)
    (by rw [norm_circleMap_zero, abs_one])).measurePreserving
  exact ((center_preserves a ha).measurePreserving.comp (h t)).prod
    ((center_preserves b hb).measurePreserving.comp (h s))

theorem sweep_mem {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (t s : ℝ) (z : X)
    (hz : z ∈ U) : sweep a b t s z ∈ U := by
  have h (u : ℝ) := (diag_preserves (circleMap 0 1 u)
    (by rw [norm_circleMap_zero, abs_one])).2
  exact ⟨((center_preserves a ha).2 _).trans ((h t _).trans hz.1),
    ((center_preserves b hb).2 _).trans ((h s _).trans hz.2)⟩

end Lee.Phase.Wt

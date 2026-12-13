import Lee.WmBase
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
A real-linear map that preserves squared Euclidean length preserves the
radially projected probability measure. The invariant ball has finite
nonzero volume and thus determines the scalar in the Haar measure formula.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory

theorem inv_linear (L : V →ₗ[ℝ] V) (h : ∀ z, ballWeight (L z) = ballWeight z) :
    MeasurePreserving L μ₀ μ₀ := by
  have hm : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hinj : Function.Injective L := by
    intro x y he
    have hz := (h (x-y)).symm
    rw [map_sub, he, sub_self] at hz
    simp only [ballWeight, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
      norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at hz
    apply Prod.ext
    · exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.2 - y.2‖]))
    · exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x.1 - y.1‖]))
  have hdet : LinearMap.det L ≠ 0 :=
    (LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).isUnit_det'.ne_zero
  have hb : L ⁻¹' ball = ball := by
    ext z
    simp only [Set.mem_preimage, ball, Set.mem_ofPred, h]
  have hv : Measure.map L volume = volume := by
    have he := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
    have eq := congrArg (fun μ : Measure V => μ ball) he
    rw [Measure.map_apply hm ball_meas, hb, smul_apply, smul_eq_mul] at eq
    have hc : ENNReal.ofReal |(LinearMap.det L)⁻¹| = 1 := by
      apply (ENNReal.mul_left_inj vol_pos.ne' vol_lt.ne).mp
      rw [one_mul, ← eq]
    rw [he, hc, one_smul]
  have hr : Measure.map L (volume.restrict ball) = volume.restrict ball := by
    simpa only [hv, hb] using (Measure.restrict_map (μ := volume) hm ball_meas).symm
  have hc : L ∘ normalize = normalize ∘ L := by
    funext z
    simp only [Function.comp_apply, normalize, h, map_smul]
  refine ⟨hm, ?_⟩
  rw [μ₀, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm normalize_meas,
    hc, ← Measure.map_map normalize_meas hm, hr]

theorem Preserves.measurePreserving {f : V → V} (h : Preserves f) :
    MeasurePreserving f μ₀ μ₀ := by
  obtain ⟨⟨L, rfl⟩, hL⟩ := h
  exact inv_linear L hL

end Lee.Phase.Wt

import Lee.WmDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging a function over a pair of angular variables preserves its
integral under a probability measure invariant under the rotations. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Set Real

private theorem rot_average_both (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Set X) (hS : IsCompact S) (hm : ∀ᵐ z ∂μ, z ∈ S)
    (R : ℝ → ℝ → X → X) (hc : Continuous (fun p : ℝ × ℝ × X => R p.1 p.2.1 p.2.2))
    (hr : ∀ t u, MeasurePreserving (R t u) μ μ)
    (hrS : ∀ t u z, z ∈ S → R t u z ∈ S) (g : X → ℝ) (hg : ContinuousOn g S) :
    Integrable (fun z => ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π, g (R t s z)) μ ∧
    (∫ z, (∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π, g (R t s z)) ∂μ) =
      (2*π)^2 * ∫ z, g z ∂μ := by
  let I := Ioc (0:ℝ) (2*π)
  let K := Icc (0:ℝ) (2*π)
  let ν : Measure ℝ := volume.restrict I
  let F : (ℝ × ℝ) × X → ℝ := fun q => g (R q.1.1 q.1.2 q.2)
  have hcF : ContinuousOn F ((K ×ˢ K) ×ˢ S) := by
    refine hg.comp (f := fun q : (ℝ × ℝ) × X => R q.1.1 q.1.2 q.2) ?_ ?_
    · have h : Continuous (fun q : (ℝ × ℝ) × X => (q.1.1, q.1.2, q.2)) := by fun_prop
      exact (hc.comp h).continuousOn
    · exact fun q hq => hrS _ _ _ hq.2
  have heμ : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hm
  have hi : Integrable F ((ν.prod ν).prod μ) := by
    rw [← heμ]
    unfold ν
    rw [Measure.prod_restrict, Measure.prod_restrict, ← IntegrableOn]
    exact (hcF.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod hS)).mono_set
      (Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Set.Subset.rfl)
  have hp : (0 : ℝ) ≤ 2*π := by positivity
  have he : (fun z => ∫ p, F (p,z) ∂ν.prod ν) =ᵐ[μ]
      (fun z => ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π, g (R t s z)) := by
    filter_upwards [hi.prod_left_ae] with z hz
    simp only [intervalIntegral.integral_of_le hp]
    exact integral_prod _ hz
  have hgi : Integrable g μ := by
    rw [← heμ]
    exact hg.integrableOn_compact hS
  have hrot (p : ℝ × ℝ) : (∫ z, F (p,z) ∂μ) = ∫ z, g z ∂μ := by
    have hrp := hr p.1 p.2
    have hgm : AEStronglyMeasurable g (μ.map (R p.1 p.2)) := by
      rw [hrp.map_eq]
      exact hgi.aestronglyMeasurable
    calc
      _ = ∫ z, g z ∂μ.map (R p.1 p.2) := (integral_map hrp.measurable.aemeasurable hgm).symm
      _ = _ := by rw [hrp.map_eq]
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_prod_symm _ hi, integral_prod _ hi]
  simp_rw [hrot]
  rw [integral_const, Measure.real_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul]
  simp only [ν, I, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp, pow_two]

theorem rot_average_int (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Set X) (hS : IsCompact S) (hm : ∀ᵐ z ∂μ, z ∈ S)
    (R : ℝ → ℝ → X → X) (hc : Continuous (fun p : ℝ × ℝ × X => R p.1 p.2.1 p.2.2))
    (hr : ∀ t u, MeasurePreserving (R t u) μ μ)
    (hrS : ∀ t u z, z ∈ S → R t u z ∈ S) (g : X → ℝ) (hg : ContinuousOn g S) :
    Integrable (fun z => ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π, g (R t s z)) μ :=
  (rot_average_both μ S hS hm R hc hr hrS g hg).1

theorem rot_average (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Set X) (hS : IsCompact S) (hm : ∀ᵐ z ∂μ, z ∈ S)
    (R : ℝ → ℝ → X → X) (hc : Continuous (fun p : ℝ × ℝ × X => R p.1 p.2.1 p.2.2))
    (hr : ∀ t u, MeasurePreserving (R t u) μ μ)
    (hrS : ∀ t u z, z ∈ S → R t u z ∈ S) (g : X → ℝ) (hg : ContinuousOn g S) :
    (∫ z, (∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π, g (R t s z)) ∂μ) =
      (2*π)^2 * ∫ z, g z ∂μ :=
  (rot_average_both μ S hS hm R hc hr hrS g hg).2

end Lee.Phase.Wt

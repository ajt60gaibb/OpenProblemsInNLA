import Lee.WtCompact
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Rotation invariance of the measure implies that the integral of each
real infinitesimal rotation vanishes. We differentiate the invariant
integral with a dominating bound on a compact parameter interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Lee.Phase.Wt
open Set Filter Topology MeasureTheory Complex
open scoped ContDiff

variable {μ : Measure X} [IsProbabilityMeasure μ]

private theorem integrable_U (hs : ∀ᵐ z ∂μ, z ∈ U) (g : F)
    (hg : ContinuousOn g U) : Integrable g μ := by
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] using
    (hg.integrableOn_compact (μ := μ) compact_U)

theorem integral_rot_deriv (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (i : Bool) (a : ℂ) (ha : ‖a‖ = 1) {f : F} (hf : Smooth f) :
    Integrable (fun x => fderiv ℝ f x (a • T i x)) μ ∧
    (∫ x, fderiv ℝ f x (a • T i x) ∂μ) = 0 := by
  let G (t : ℝ) (x : X) := fderiv ℝ f (rot i a t x) (rotVelocity i a t x)
  let H (t : ℝ) (x : X) := f (rot i a t x)
  let R := Function.uncurry (rot i a)
  let V := Function.uncurry (rotVelocity i a)
  let K := Icc (-1:ℝ) 1
  have hk : K ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hc : ContinuousOn (Function.uncurry G) (K ×ˢ U) := by
    have hfd : ContinuousOn (fun w => fderiv ℝ f (R w)) (K ×ˢ U) := by
      intro w hw
      have hw' : R w ∈ U := rot_mem i a ha w.1 hw.2
      have hfc := (hf _ hw').continuousAt_fderiv (by simp)
      exact (hfc.comp (f := R) (continuous_rot i a).continuousAt).continuousWithinAt
    exact hfd.clm_apply (continuous_rotVelocity i a).continuousOn
  have hfint : Integrable f μ :=
    integrable_U hs f fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hint (t : ℝ) : Integrable (H t) μ :=
    (hi i a ha t).integrable_comp_of_integrable hfint
  have hgint : Integrable (G 0) μ := by
    apply integrable_U hs
    have hc' : Continuous (fun x : X => ((0:ℝ), x)) := continuous_const.prodMk continuous_id
    have hmap : MapsTo (fun x : X => ((0:ℝ), x)) U (K ×ˢ U) :=
      fun x hx => ⟨mem_of_mem_nhds hk, hx⟩
    have hh := hc.comp hc'.continuousOn hmap
    exact hh
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod compact_U).exists_bound_of_continuousOn hc
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ K, ‖G t x‖ ≤ C :=
    hs.mono fun x hx t ht => hC (t,x) ⟨ht,hx⟩
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ K, HasDerivAt (fun z => H z x) (G t x) t := by
    refine hs.mono fun x hx t _ => ?_
    have hfx := (hf _ (rot_mem i a ha t hx)).differentiableAt (by simp)
    exact hfx.hasFDerivAt.comp_hasDerivAt (f := fun s => rot i a s x) t (rot_hasDerivAt i a t x)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := H) (F' := G) (bound := fun _ => C) hk
    (Eventually.of_forall fun t => (hint t).aestronglyMeasurable) (hint _)
    hgint.aestronglyMeasurable hbound (integrable_const _) hdiff).2
  have hconstant : (fun t => ∫ x, H t x ∂μ) = fun _ : ℝ => ∫ x, f x ∂μ := by
    funext t
    have hm : AEStronglyMeasurable f (μ.map (rot i a t)) := by
      rw [(hi i a ha t).map_eq]
      exact hfint.aestronglyMeasurable
    have he := integral_map (hi i a ha t).measurable.aemeasurable hm
    rw [(hi i a ha t).map_eq] at he
    exact he.symm
  rw [hconstant] at hder
  have hz : (∫ x, G 0 x ∂μ) = 0 := hder.unique (hasDerivAt_const _ _)
  simpa only [G, rot_zero, rotVelocity_zero] using And.intro hgint hz

theorem ibp_zero (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (i : Bool) {f : F} (hf : Smooth f) :
    (∫ x, L i f x ∂μ) = 0 := by
  have hr := integral_rot_deriv hs hi i 1 norm_one hf
  simp only [one_smul] at hr
  have hj := integral_rot_deriv hs hi i I norm_I hf
  unfold L
  rw [integral_div, integral_add hr.1 (hj.1.const_mul _), integral_const_mul, hr.2, hj.2]
  simp

end Lee.Phase.Wt

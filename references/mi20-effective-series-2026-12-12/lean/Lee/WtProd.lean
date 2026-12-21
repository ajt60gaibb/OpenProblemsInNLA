import Lee.WtCore
import Lee.WtCompact
import Lee.WtDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
The real part of the weighted pairing on the compact product of spheres.
All integral identities only use smoothness on that product, and allow the
measure to be any probability measure concentrated there.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Complex
open scoped ContDiff ComplexConjugate
variable {μ : Measure X} [IsProbabilityMeasure μ] {ψ : X → ℝ} {u v w : F}

theorem Smooth.adj (hu : Smooth u) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (t : ℝ) (i : Bool) : Smooth (adj ψ t i u) :=
  (hu.B i).neg.add ((((Smooth.cplx hp).B i).mul hu).smul (t:ℂ))

theorem Smooth.A (hu : Smooth u) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (t : ℝ) : Smooth (A ψ t u) :=
  ((hu.L false).adj hp t false).add ((hu.L true).adj hp t true)

theorem integrable_on_U {E : Type} [NormedAddCommGroup E]
    (hs : ∀ᵐ z ∂μ, z ∈ U) {f : X → E} (hf : ContinuousOn f U) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact hf.integrableOn_compact compact_U

theorem Smooth.integrable (hu : Smooth u) (hs : ∀ᵐ z ∂μ, z ∈ U) : Integrable u μ :=
  integrable_on_U hs hu.continuousOn

theorem integrable_prod (hs : ∀ᵐ z ∂μ, z ∈ U)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ) (hu : Smooth u) (hv : Smooth v) :
    Integrable (fun z => Real.exp (-t * ψ z) * (u z * conj (v z)).re) μ := by
  have hc : ContinuousOn ψ U := fun z hz => (hp z hz).continuousAt.continuousWithinAt
  exact integrable_on_U hs (((continuousOn_const.mul hc).rexp).mul
    (Complex.continuous_re.comp_continuousOn (hu.mul hv.conj).continuousOn))

theorem integrable_sq (hs : ∀ᵐ z ∂μ, z ∈ U)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ) (hu : Smooth u) :
    Integrable (fun z => Real.exp (-t * ψ z) * ‖u z‖^2) μ := by
  simpa only [Complex.mul_conj, ofReal_re, Complex.normSq_eq_norm_sq] using
    integrable_prod hs hp t hu hu

theorem prod_comm (μ : Measure X) (ψ : X → ℝ) (t : ℝ) (u v : F) :
    prod μ ψ t u v = prod μ ψ t v u := by
  unfold prod
  apply integral_congr_ae
  filter_upwards with z
  simp only [mul_re, conj_re, conj_im]
  ring

theorem prod_self (μ : Measure X) (ψ : X → ℝ) (t : ℝ) (u : F) :
    prod μ ψ t u u = Sq μ ψ t u := by
  simp only [prod, Sq, Complex.mul_conj, ofReal_re, Complex.normSq_eq_norm_sq]

theorem prod_symm (μ : Measure X) (ψ : X → ℝ) (t : ℝ) (u v : F) :
    prod μ ψ t u v = prod μ ψ t v u := prod_comm μ ψ t u v

theorem sq_eq_prod (μ : Measure X) (ψ : X → ℝ) (t : ℝ) (u : F) :
    Sq μ ψ t u = prod μ ψ t u u := (prod_self μ ψ t u).symm

omit [IsProbabilityMeasure μ] in
theorem prod_congr (hs : ∀ᵐ z ∂μ, z ∈ U) (ψ : X → ℝ) (t : ℝ) {u' v' : F}
    (hu : Set.EqOn u u' U) (hv : Set.EqOn v v' U) :
    prod μ ψ t u v = prod μ ψ t u' v' := by
  unfold prod
  apply integral_congr_ae
  filter_upwards [hs] with z hz
  rw [hu hz, hv hz]

theorem prod_add_left (hs : ∀ᵐ z ∂μ, z ∈ U)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ) (hu : Smooth u) (hv : Smooth v) (hw : Smooth w) :
    prod μ ψ t (u+v) w = prod μ ψ t u w + prod μ ψ t v w := by
  simp only [prod, Pi.add_apply, add_mul, Complex.add_re, mul_add]
  exact integral_add (integrable_prod hs hp t hu hw) (integrable_prod hs hp t hv hw)

theorem prod_add_right (hs : ∀ᵐ z ∂μ, z ∈ U)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ) (hu : Smooth u) (hv : Smooth v) (hw : Smooth w) :
    prod μ ψ t u (v+w) = prod μ ψ t u v + prod μ ψ t u w := by
  rw [prod_comm _ _ _ u (v+w), prod_add_left hs hp t hv hw hu,
    prod_comm _ _ _ v u, prod_comm _ _ _ w u]

theorem prod_sub_left (hs : ∀ᵐ z ∂μ, z ∈ U)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ) (hu : Smooth u) (hv : Smooth v) (hw : Smooth w) :
    prod μ ψ t (u-v) w = prod μ ψ t u w - prod μ ψ t v w := by
  simp only [prod, Pi.sub_apply, sub_mul, Complex.sub_re, mul_sub]
  exact integral_sub (integrable_prod hs hp t hu hw) (integrable_prod hs hp t hv hw)

theorem prod_sub_right (hs : ∀ᵐ z ∂μ, z ∈ U)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ) (hu : Smooth u) (hv : Smooth v) (hw : Smooth w) :
    prod μ ψ t u (v-w) = prod μ ψ t u v - prod μ ψ t u w := by
  rw [prod_comm _ _ _ u (v-w), prod_sub_left hs hp t hv hw hu,
    prod_comm _ _ _ v u, prod_comm _ _ _ w u]

end Lee.Phase.Wt

import Lee.WtProd
import Lee.WtIBP

/-!
Weighted integration by parts on the product of two unit spheres. Differentiate
the full weighted product and use invariance under the infinitesimal rotations.
The resulting real pairing has adjoint `-Bᵢ + t (Bᵢ ψ)`.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Complex
open scoped ContDiff ComplexConjugate
variable {μ : Measure X} [IsProbabilityMeasure μ] {ψ : X → ℝ} {u v : F}

private def density (ψ : X → ℝ) (t : ℝ) : F :=
  fun x => Complex.exp ((-(t:ℂ) • cplx ψ : F) x)

private theorem density_smooth (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ) :
    Smooth (density ψ t) :=
  ((Smooth.cplx hp).smul (-(t:ℂ))).exp

private theorem density_value (ψ : X → ℝ) (t : ℝ) (z : X) :
    density ψ t z = (Real.exp (-t * ψ z) : ℂ) := by
  simp only [density, Pi.smul_apply, smul_eq_mul, cplx, Complex.ofReal_exp,
    ofReal_mul, ofReal_neg]

private theorem weighted_product_rule (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ)
    (i : Bool) (hu : Smooth u) (hv : Smooth v) {z : X} (hz : z ∈ U) :
    L i (density ψ t * (u * (fun x => conj (v x)))) z =
      (Real.exp (-t * ψ z) : ℂ) * (L i u z * conj (v z) - u z * conj (adj ψ t i v z)) := by
  have hd : L i (density ψ t) z = density ψ t z * (-(t:ℂ) * L i (cplx ψ) z) := by
    unfold density
    rw [L_exp i ((Smooth.cplx hp).smul (-(t:ℂ))) hz, L_smul i _ (Smooth.cplx hp) hz]
  have hb : conj (B i (cplx ψ) z) = L i (cplx ψ) z := by
    simp [B, cplx]
    rfl
  rw [L_mul i (density_smooth hp t) (hu.mul hv.conj) hz, hd, L_mul i hu hv.conj hz,
    L_conj, density_value]
  simp only [adj, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    map_add, map_neg, map_mul, conj_ofReal, hb]
  ring

/-- Each tangential derivative has the prescribed weighted adjoint for any
invariant probability measure concentrated on the product of spheres. -/
theorem ibp (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (t : ℝ) (i : Bool) (hu : Smooth u) (hv : Smooth v) :
    prod μ ψ t (L i u) v = prod μ ψ t u (adj ψ t i v) := by
  let f : F := density ψ t * (u * (fun x => conj (v x)))
  have hf : Smooth f := (density_smooth hp t).mul (hu.mul hv.conj)
  have he : (∫ z, (L i f z).re ∂μ) = 0 := by
    change (∫ z, reCLM (L i f z) ∂μ) = 0
    rw [reCLM.integral_comp_comm ((hf.L i).integrable hs), ibp_zero hs hi i hf, map_zero]
  apply sub_eq_zero.mp
  unfold prod
  rw [← integral_sub (integrable_prod hs hp t (hu.L i) hv)
      (integrable_prod hs hp t hu (hv.adj hp t i)), ← he]
  apply integral_congr_ae
  filter_upwards [hs] with z hz
  dsimp only [f]
  rw [weighted_product_rule hp t i hu hv hz, Complex.re_ofReal_mul, Complex.sub_re, mul_sub]

end Lee.Phase.Wt

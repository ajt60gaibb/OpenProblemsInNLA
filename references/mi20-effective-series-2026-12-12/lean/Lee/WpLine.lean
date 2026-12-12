import Lee.WpLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The mixed tangential derivative of the logarithm of a sum of squares.
Nonvanishing is needed only at the point where the identity is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex Filter Topology
open scoped ContDiff ComplexConjugate

private theorem L_local {f g : F} {z : X} (i : Bool) (h : f =ᶠ[𝓝 z] g) :
    L i f z = L i g z := by
  simp only [L, h.fderiv_eq (𝕜 := ℝ)]

private theorem L_local_mul {f g : F} {z : X} (i : Bool)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L i (f * g) z = L i f z * g z + f z * L i g z := by
  simp only [L, fderiv_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem L_local_div {f g : F} {z : X} (i : Bool)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hne : g z ≠ 0) :
    L i (f / g) z = (L i f z * g z - f z * L i g z) / (g z)^2 := by
  have hd : DifferentiableAt ℝ (f / g) z := by
    rw [div_eq_mul_inv]
    exact hf.mul (hg.inv hne)
  have he : f =ᶠ[𝓝 z] (f/g)*g := by
    filter_upwards [hg.continuousAt.eventually_ne hne] with x hx
    exact (div_mul_cancel₀ _ hx).symm
  have hh := (L_local i he).trans (L_local_mul i hd hg)
  rw [Pi.div_apply] at hh
  rw [hh]
  field_simp
  ring

private theorem cplx_fderiv {s : X → ℝ} {z : X} (hs : DifferentiableAt ℝ s z) :
    fderiv ℝ (cplx s) z = ofRealCLM.comp (fderiv ℝ s z) :=
  (ofRealCLM.hasFDerivAt.comp z hs.hasFDerivAt).fderiv

private theorem B_cplx_eq (i : Bool) (s : X → ℝ) (z : X) :
    B i (cplx s) z = conj (L i (cplx s) z) := by
  unfold B cplx
  simp

private theorem B_log {s : X → ℝ} {z : X} (i : Bool) (hs : DifferentiableAt ℝ s z)
    (hne : s z ≠ 0) :
    B i (cplx (fun x => Real.log (s x))) z = B i (cplx s) z / (s z : ℂ) := by
  rw [B_cplx_eq, B_cplx_eq]
  have h : L i (cplx (fun x => Real.log (s x))) z = L i (cplx s) z / (s z : ℂ) := by
    simp only [L, cplx_fderiv (hs.log hne), cplx_fderiv hs, fderiv.log hs hne,
      ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      ofRealCLM_apply, ofReal_mul, ofReal_inv, div_eq_mul_inv]
    ring
  rw [h, map_div₀, conj_ofReal]

/-- After adding the degree term, the mixed second derivative is the
normalized Gram determinant expression. -/
theorem LB_logsum {ι : Type} [Fintype ι] {N : ℕ} {f : ι → F}
    (hf : ∀ k, Good N (f k)) (i j : Bool) (z : X) (hz : z ∈ U) (hp : 0 < sumSq f z) :
    L j (B i (cplx (fun z => Real.log (sumSq f z)))) z + (if i=j then (N:ℂ) else 0) =
      (((∑ k, B i (f k) z * conj (B j (f k) z)) * (sumSq f z : ℂ) -
        (∑ k, B i (f k) z * conj (f k z)) * (∑ k, f k z * conj (B j (f k) z))) /
          (sumSq f z : ℂ)^2) := by
  let g : F := fun w => ∑ k, B i (f k) w * conj (f k w)
  have he : B i (cplx (fun w => Real.log (sumSq f w))) =ᶠ[𝓝 z] g / cplx (sumSq f) := by
    filter_upwards [(diff_sumSq hf z).continuousAt.eventually_ne hp.ne'] with w hw
    exact (B_log i (diff_sumSq hf w) hw).trans (by rw [B_sumSq hf]; rfl)
  have hd : DifferentiableAt ℝ (cplx (sumSq f)) z :=
    ofRealCLM.differentiableAt.comp z (diff_sumSq hf z)
  have hne : (sumSq f z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  rw [L_local j he, L_local_div j (diff_B_sumSq hf i z) hd hne,
    L_sumSq hf, LB_sumSq hf i j z hz]
  unfold cplx
  field_simp
  ring

end Lee.Phase.Wt

import Lee.WpDef
import Lee.WtDiff

/-!
Adding smooth weights and multiplying by a nonnegative real preserves
the curvature condition with the corresponding change in degree.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Filter Topology
open scoped ContDiff ComplexConjugate

private theorem diff_near {f : F} (hf : Smooth f) {z : X} (hz : z ∈ U) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y := by
  have hc : ContDiffAt ℝ 1 f z := (hf z hz).of_le (by simp)
  filter_upwards [hc.eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

private theorem L_affine_at {f g : F} {z : X} (i : Bool) (a : ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L i (a • f + g) z = a * L i f z + L i g z := by
  rw [show (a • f : F) = fun x => a * f x from rfl]
  simp only [L, fderiv_add (hf.const_mul a) hg, fderiv_const_mul hf a,
    add_apply, smul_apply, smul_eq_mul]
  ring

private theorem LB_affine {f g : F} {z : X} (i j : Bool) (a : ℂ)
    (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    L j (B i (a • f + g)) z = a * L j (B i f) z + L j (B i g) z := by
  have hB : B i (a • f + g) =ᶠ[𝓝 z] a • B i f + B i g := by
    filter_upwards [diff_near hf.conj hz, diff_near hg.conj hz] with y hy hy'
    have hc : (fun x => conj ((a • f + g) x)) =
        ((conj a) • (fun x => conj (f x)) + (fun x => conj (g x)) : F) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    rw [B, hc, L_affine_at i (conj a) hy hy']
    simp only [B, map_add, map_mul, starRingEnd_self_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (L_affine_at j a ((hf.B i).diff hz) ((hg.B i).diff hz))
  rw [L, L, hB.fderiv_eq (𝕜 := ℝ)]

theorem Curved.mix {n m t : ℕ} {u v : X → ℝ} {a : ℝ} (h : Curved n u) (g : Curved m v)
    (hu : ∀ z ∈ U, ContDiffAt ℝ ∞ u z) (hv : ∀ z ∈ U, ContDiffAt ℝ ∞ v z)
    (ha : 0 ≤ a) (ht : a*n + m = (t:ℝ)) : Curved t (fun z => a*u z + v z) := by
  intro z hz w
  have hUV : cplx (fun z => a*u z + v z) = (a:ℂ) • cplx u + cplx v := by
    funext y
    simp [cplx]
  have htm : (a:ℂ) * n + m = (t:ℂ) := by exact_mod_cast ht
  have he (i j : Bool) :
      (L j (B i (cplx (fun z => a*u z + v z))) z + (if i=j then (t:ℂ) else 0)) *
        w i * conj (w j) =
      (a:ℂ) * ((L j (B i (cplx u)) z + (if i=j then (n:ℂ) else 0)) * w i * conj (w j)) +
      (L j (B i (cplx v)) z + (if i=j then (m:ℂ) else 0)) * w i * conj (w j) := by
    rw [hUV, LB_affine i j a (Smooth.cplx hu) (Smooth.cplx hv) hz, ← htm]
    split <;> ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re,
    Complex.re_ofReal_mul]
  exact add_nonneg (mul_nonneg ha (h z hz w)) (g z hz w)

end Lee.Phase.Wt

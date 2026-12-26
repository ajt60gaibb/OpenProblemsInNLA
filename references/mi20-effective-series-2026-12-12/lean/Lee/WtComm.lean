import Lee.WtEquiv
import Mathlib.Analysis.Calculus.VectorField

/-!
The tangential complex derivatives on the product of two unit spheres.
We compute brackets of four real linear vector fields and identify the
one remaining real derivative by the circle action.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ContDiff ComplexConjugate Topology
variable {f g : F} {z : X}

private def fieldT (i : Bool) (a : ℂ) : X →L[ℝ] X :=
  a • (LinearMap.toContinuousLinearMap ({
    toFun := T i
    map_add' := by
      intro x y
      cases i <;> simp [T, J] <;> exact add_comm _ _
    map_smul' := by
      intro c x
      cases i <;> simp [T, J, Complex.real_smul]
  } : X →ₗ[ℝ] X))

private theorem fieldT_apply (i : Bool) (a : ℂ) (z : X) :
    fieldT i a z = a • T i z := rfl

private def rotateDir (i : Bool) (z : X) : X :=
  if i then (0,I • z.2) else (I • z.1,0)

private def D (i : Bool) (a : ℂ) (f : F) : F :=
  fun z => fderiv ℝ f z (fieldT i a z)

private theorem smooth_D (i : Bool) (a : ℂ) (hf : Smooth f) :
    Smooth (D i a f) := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := (hf z hz).fderiv_right (by simp)
  exact hd.clm_apply (fieldT i a).contDiff.contDiffAt

private theorem bracket_D (i j : Bool) (a b : ℂ) (hf : Smooth f) (hz : z ∈ U) :
    D j b (D i a f) z - D i a (D j b f) z =
    fderiv ℝ f z (fieldT i a (fieldT j b z) - fieldT j b (fieldT i a z)) := by
  have h := VectorField.fderiv_apply_lieBracket (hf z hz) (by simp)
    ((fieldT j b).differentiableAt) ((fieldT i a).differentiableAt)
  rw [VectorField.lieBracket, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at h
  exact h.symm

private theorem bracket_same (i j : Bool) (a : ℂ) (hf : Smooth f) (hz : z ∈ U) :
    D j a (D i a f) z = D i a (D j a f) z := by
  apply sub_eq_zero.mp
  rw [bracket_D i j a a hf hz]
  suffices hh : fieldT i a (fieldT j a z) = fieldT j a (fieldT i a z) by
    rw [hh, sub_self, map_zero]
  cases i <;> cases j <;> simp [fieldT_apply, T, J] <;> rfl

private theorem mixed (i j : Bool) (hf : Smooth f) (hz : z ∈ U) :
    D j I (D i 1 f) z = D i 1 (D j I f) z +
      2 * (if i=j then fderiv ℝ f z (rotateDir i z) else 0) := by
  rw [add_comm, ← sub_eq_iff_eq_add, bracket_D i j 1 I hf hz]
  have hh : fieldT i 1 (fieldT j I z) - fieldT j I (fieldT i 1 z) =
      if i=j then rotateDir i z + rotateDir i z else 0 := by
    cases i <;> cases j <;>
      simp [fieldT_apply, T, J, rotateDir, sub_eq_add_neg] <;> rfl
  rw [hh]
  split <;> simp [two_mul]

private def M (i : Bool) (c : ℂ) (f : F) : F :=
  (2 : ℂ)⁻¹ • (D i 1 f + c • D i I f)

private theorem M_apply (i : Bool) (c : ℂ) (f : F) (z : X) :
    M i c f z = (D i 1 f z + c * D i I f z) / 2 := by
  simp only [M, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]

private theorem D_smul (i : Bool) (a c : ℂ) (hf : Smooth f) (hz : z ∈ U) :
    D i a (c • f) z = c * D i a f z := by
  change fderiv ℝ (fun x => c * f x) z _ = _
  rw [fderiv_const_mul (hf.diff hz), smul_apply]
  rfl

private theorem D_add (i : Bool) (a : ℂ) (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    D i a (f + g) z = D i a f z + D i a g z := by
  simp only [D, fderiv_add (hf.diff hz) (hg.diff hz), add_apply]

private theorem D_M (i j : Bool) (a c : ℂ) (hf : Smooth f) (hz : z ∈ U) :
    D j a (M i c f) z = (D j a (D i 1 f) z + c * D j a (D i I f) z) / 2 := by
  have hs := smooth_D i 1 hf
  have ht := smooth_D i I hf
  rw [M, D_smul _ _ _ (hs.add (ht.smul c)) hz, D_add _ _ hs (ht.smul c) hz,
    D_smul _ _ _ ht hz, div_eq_inv_mul]

private theorem bracket_M (i j : Bool) (a b : ℂ) (hf : Smooth f) (hz : z ∈ U) :
    M j b (M i a f) z = M i a (M j b f) z +
      (b-a)/2 * (if i=j then fderiv ℝ f z (rotateDir i z) else 0) := by
  rw [M_apply, M_apply i, D_M _ _ _ _ hf hz, D_M _ _ _ _ hf hz,
    D_M _ _ _ _ hf hz, D_M _ _ _ _ hf hz, bracket_same i j 1 hf hz,
    bracket_same i j I hf hz, mixed i j hf hz, mixed j i hf hz]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    ring
  · simp only [h, Ne.symm h, ite_false]
    ring

private theorem L_def (i : Bool) (f : F) : L i f = M i I f := by
  ext1 z
  rw [M_apply]
  simp [D, fieldT_apply, L]

private theorem B_def (i : Bool) (hf : DifferentiableAt ℝ f z) :
    B i f z = M i (-I) f z := by
  rw [M_apply, B_eq i hf]
  simp [D, fieldT_apply, sub_eq_add_neg]

theorem L_L (i j : Bool) {f:F} (hf : Smooth f) {z:X} (hz:z∈U) :
    L j (L i f) z = L i (L j f) z := by
  simp only [L_def]
  rw [bracket_M i j I I hf hz, sub_self, zero_div, zero_mul, add_zero]


private theorem smooth_M (i : Bool) (a : ℂ) (hf : Smooth f) :
    Smooth (M i a f) :=
  ((smooth_D i 1 hf).add ((smooth_D i I hf).smul a)).smul _

private theorem commutator (i j : Bool) (hf : Smooth f) (hz : z ∈ U) :
    L j (B i f) z = B i (L j f) z +
      I * (if i=j then fderiv ℝ f z (rotateDir i z) else 0) := by
  have he : Set.EqOn (B i f) (M i (-I) f) U := fun _ h => B_def i (hf.diff h)
  rw [L_congr j (hf.B i) (smooth_M i (-I) hf) he hz, B_def i ((hf.L j).diff hz),
    L_def j, L_def j, bracket_M i j (-I) I hf hz]
  ring

private def vary (i : Bool) (a : ℂ) (z : X) : X :=
  if i then (z.1, a • z.2) else (a • z.1,z.2)

private theorem orbit_deriv (i : Bool) (z : X) :
    HasDerivAt (fun t : ℝ => vary i (Complex.exp (t * I)) z) (rotateDir i z) 0 := by
  have hs : HasDerivAt (fun t : ℝ => Complex.exp (t * I)) I 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).cexp)
  cases i
  · exact (hs.smul_const z.1).prodMk (hasDerivAt_const _ _)
  · exact (hasDerivAt_const _ _).prodMk (hs.smul_const z.2)

private theorem weight_deriv (i : Bool) (n : ℕ) (hf : Smooth f)
    (he : ∀ a : ℂ, ‖a‖ = 1 → f (vary i a z) = a^n * f z) (hz : z ∈ U) :
    fderiv ℝ f z (rotateDir i z) = (n:ℂ) * I * f z := by
  let γ : ℝ → X := fun t => vary i (Complex.exp (t * I)) z
  have h0 : γ 0 = z := by cases i <;> simp [γ, vary]
  have h1 : HasFDerivAt f (fderiv ℝ f z) (γ 0) := h0.symm ▸ (hf.diff hz).hasFDerivAt
  have hd : HasDerivAt (f ∘ γ) (fderiv ℝ f z (rotateDir i z)) 0 :=
    h1.comp_hasDerivAt 0 (orbit_deriv i z)
  have heq : f ∘ γ = (fun t : ℝ => Complex.exp (t * I)^n * f z) :=
    funext fun t => he _ (Complex.norm_exp_ofReal_mul_I t)
  rw [heq] at hd
  have hs : HasDerivAt (fun t : ℝ => Complex.exp (t * I)) I 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).cexp)
  exact hd.unique (by simpa using ((hs.pow n).mul_const (f z)))

private theorem mixed_weight (i j : Bool) (n : ℕ) (hf : Smooth f)
    (he : ∀ a : ℂ, ‖a‖ = 1 → f (vary i a z) = a^n * f z) (hz : z ∈ U) :
    L j (B i f) z = B i (L j f) z - (if i=j then (n:ℂ) else 0)*f z := by
  rw [commutator i j hf hz, weight_deriv i n hf he hz]
  split
  · rw [← mul_assoc I, mul_left_comm I (n:ℂ), I_mul_I]
    ring
  · ring

theorem L_B (i j : Bool) {n : ℕ} {f : F} (hf : Smooth f) (he : Equiv n f)
    {z : X} (hz : z ∈ U) :
    L j (B i f) z = B i (L j f) z - (if i=j then (n:ℂ) else 0)*f z := by
  apply mixed_weight i j n hf _ hz
  intro a ha
  cases i
  · simpa [vary] using he a 1 ha norm_one z hz
  · simpa [vary] using he 1 a norm_one ha z hz


/-- For the derivative in coordinate i, the weight in that coordinate has
increased by two. The other circle weight plays no role in the bracket. -/
theorem L_B_L (i j : Bool) {n : ℕ} {f : F} (hf : Smooth f) (he : Equiv n f)
    {z : X} (hz : z ∈ U) :
    L j (B i (L i f)) z =
      B i (L j (L i f)) z - (if i=j then (n:ℂ)+2 else 0)*L i f z := by
  have he' : ∀ a : ℂ, ‖a‖ = 1 → L i f (vary i a z) = a^(n+2) * L i f z := by
    intro a ha
    cases i
    · simpa [vary, pow_add] using equiv_L false hf he a 1 ha norm_one z hz
    · simpa [vary, pow_add] using equiv_L true hf he 1 a norm_one ha z hz
  simpa only [Nat.cast_add, Nat.cast_ofNat] using mixed_weight i j (n+2) (hf.L i) he' hz

end Lee.Phase.Wt

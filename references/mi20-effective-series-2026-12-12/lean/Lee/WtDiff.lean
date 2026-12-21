import Lee.WtCompact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-!
Tangential calculus on the product of two unit spheres. We work with ambient real
derivatives, then use curves on the spheres to show that only the restriction
of a smooth function to the product matters.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ContDiff ComplexConjugate

variable {f g : F} {z : X} {ψ : X → ℝ}

theorem Smooth.diff (hf : Smooth f) (hz : z ∈ U) : DifferentiableAt ℝ f z :=
  (hf z hz).differentiableAt (by simp)

theorem Smooth.cont (hf : Smooth f) (hz : z ∈ U) : ContinuousAt f z :=
  (hf z hz).continuousAt

theorem Smooth.continuousOn (hf : Smooth f) : ContinuousOn f U :=
  fun _ hz => (hf.cont hz).continuousWithinAt

theorem Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth (f + g) :=
  fun z hz => (hf z hz).add (hg z hz)

theorem Smooth.sub (hf : Smooth f) (hg : Smooth g) : Smooth (f - g) :=
  fun z hz => (hf z hz).sub (hg z hz)

theorem Smooth.mul (hf : Smooth f) (hg : Smooth g) : Smooth (f * g) :=
  fun z hz => (hf z hz).mul (hg z hz)

theorem Smooth.neg (hf : Smooth f) : Smooth (-f) :=
  fun z hz => (hf z hz).neg

theorem Smooth.smul (hf : Smooth f) (c : ℂ) : Smooth (c • f) :=
  fun z hz => (hf z hz).const_smul c

theorem Smooth.const (c : ℂ) : Smooth (fun _ => c) :=
  fun _ _ => contDiffAt_const

theorem Smooth.zero : Smooth 0 :=
  Smooth.const 0

theorem Smooth.conj (hf : Smooth f) : Smooth (fun x => conj (f x)) :=
  fun z hz => Complex.conjCLE.contDiff.contDiffAt.comp z (hf z hz)

theorem Smooth.cplx (hψ : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) : Smooth (cplx ψ) :=
  fun z hz => Complex.ofRealCLM.contDiff.contDiffAt.comp z (hψ z hz)

theorem Smooth.exp (hf : Smooth f) : Smooth (fun x => Complex.exp (f x)) :=
  fun z hz => (hf z hz).cexp

theorem contDiff_J : ContDiff ℝ ∞ J := by
  exact (Complex.conjCLE.contDiff.comp contDiff_snd).prodMk
    (Complex.conjCLE.contDiff.comp contDiff_fst).neg

theorem contDiff_T (i : Bool) : ContDiff ℝ ∞ (T i) := by
  cases i
  · exact (contDiff_J.comp contDiff_fst).prodMk contDiff_const
  · exact contDiff_const.prodMk (contDiff_J.comp contDiff_snd)

theorem Smooth.L (hf : Smooth f) (i : Bool) : Smooth (L i f) := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := (hf z hz).fderiv_right (by simp)
  have ht := (contDiff_T i).contDiffAt (x := z)
  exact ((hd.clm_apply ht).add (contDiffAt_const.mul
    (hd.clm_apply (ht.const_smul I)))).div_const _

theorem Smooth.B (hf : Smooth f) (i : Bool) : Smooth (B i f) :=
  (hf.conj.L i).conj


theorem B_eq (i : Bool) (hf : DifferentiableAt ℝ f z) :
    B i f z = (fderiv ℝ f z (T i z) - I * fderiv ℝ f z (I • T i z)) / 2 := by
  have hc : fderiv ℝ (fun x => conj (f x)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
    Complex.conjCLE.toContinuousLinearMap.fderiv_comp_left hf
  simp [B, L, hc, sub_eq_add_neg, map_ofNat]

theorem L_holo (i : Bool) (hf : DifferentiableAt ℂ f z) : L i f z = 0 := by
  rw [L, (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  change (fderiv ℂ f z (T i z) + I * fderiv ℂ f z (I • T i z)) / 2 = 0
  simp only [map_smul, smul_eq_mul,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

theorem L_add_at (i : Bool) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L i (f+g) z = L i f z + L i g z := by
  simp only [L, fderiv_add hf hg, add_apply]
  ring

theorem L_sub_at (i : Bool) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L i (f-g) z = L i f z - L i g z := by
  simp only [L, fderiv_sub hf hg, sub_apply]
  ring

theorem L_mul_at (i : Bool) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    L i (f*g) z = L i f z * g z + f z * L i g z := by
  simp only [L, fderiv_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem L_smul_at (i : Bool) (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    L i (c • f) z = c * L i f z := by
  change L i (fun x => c * f x) z = _
  simp only [L, fderiv_const_mul hf c, smul_apply, smul_eq_mul]
  ring

theorem L_add (i : Bool) (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    L i (f+g) z = L i f z + L i g z :=
  L_add_at i (hf.diff hz) (hg.diff hz)

theorem L_sub (i : Bool) (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    L i (f-g) z = L i f z - L i g z :=
  L_sub_at i (hf.diff hz) (hg.diff hz)

theorem L_mul (i : Bool) (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    L i (f*g) z = L i f z * g z + f z * L i g z :=
  L_mul_at i (hf.diff hz) (hg.diff hz)

theorem L_smul (i : Bool) (c : ℂ) (hf : Smooth f) (hz : z ∈ U) :
    L i (c • f) z = c * L i f z :=
  L_smul_at i c (hf.diff hz)

theorem B_add_at (i : Bool) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    B i (f+g) z = B i f z + B i g z := by
  rw [B_eq i (hf.add hg), B_eq i hf, B_eq i hg]
  simp only [fderiv_add hf hg, add_apply]
  ring

theorem B_sub_at (i : Bool) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    B i (f-g) z = B i f z - B i g z := by
  rw [B_eq i (hf.sub hg), B_eq i hf, B_eq i hg]
  simp only [fderiv_sub hf hg, sub_apply]
  ring

theorem B_mul_at (i : Bool) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    B i (f*g) z = B i f z * g z + f z * B i g z := by
  rw [B_eq i (hf.mul hg), B_eq i hf, B_eq i hg]
  simp only [fderiv_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem B_smul_at (i : Bool) (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    B i (c • f) z = c * B i f z := by
  change B i (fun x => c * f x) z = _
  rw [B_eq i (hf.const_mul c), B_eq i hf]
  simp only [fderiv_const_mul hf c, smul_apply, smul_eq_mul]
  ring

theorem B_add (i : Bool) (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    B i (f+g) z = B i f z + B i g z :=
  B_add_at i (hf.diff hz) (hg.diff hz)

theorem B_sub (i : Bool) (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    B i (f-g) z = B i f z - B i g z :=
  B_sub_at i (hf.diff hz) (hg.diff hz)

theorem B_mul (i : Bool) (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    B i (f*g) z = B i f z * g z + f z * B i g z :=
  B_mul_at i (hf.diff hz) (hg.diff hz)

theorem B_smul (i : Bool) (c : ℂ) (hf : Smooth f) (hz : z ∈ U) :
    B i (c • f) z = c * B i f z :=
  B_smul_at i c (hf.diff hz)

theorem L_neg (i : Bool) (hf : Smooth f) (hz : z ∈ U) :
    L i (-f) z = -L i f z := by
  simpa using L_smul i (-1) hf hz

theorem L_const (i : Bool) (c : ℂ) (z : X) : L i (fun _ => c) z = 0 := by
  simp [L]

theorem L_exp (i : Bool) (hf : Smooth f) (hz : z ∈ U) :
    L i (fun x => Complex.exp (f x)) z = Complex.exp (f z) * L i f z := by
  simp only [L, (hf.diff hz).hasFDerivAt.cexp.fderiv, smul_apply, smul_eq_mul]
  ring

theorem L_conj (i : Bool) (f : F) (z : X) :
    L i (fun x => conj (f x)) z = conj (B i f z) := by simp [B]

theorem B_conj (i : Bool) (f : F) (z : X) :
    B i (fun x => conj (f x)) z = conj (L i f z) := by simp [B]

theorem B_neg (i : Bool) (hf : Smooth f) (hz : z ∈ U) :
    B i (-f) z = -B i f z := by
  simpa using B_smul i (-1) hf hz

theorem B_const (i : Bool) (c : ℂ) (z : X) : B i (fun _ => c) z = 0 := by
  simp [B, L_const]

theorem B_exp (i : Bool) (hf : Smooth f) (hz : z ∈ U) :
    B i (fun x => Complex.exp (f x)) z = Complex.exp (f z) * B i f z := by
  rw [B_eq i (hf.diff hz).cexp, B_eq i (hf.diff hz)]
  simp only [(hf.diff hz).hasFDerivAt.cexp.fderiv, smul_apply, smul_eq_mul]
  ring

private theorem directional_congr (i : Bool) (a : ℂ) (ha : ‖a‖ = 1)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (he : Set.EqOn f g U)
    (hz : z ∈ U) : fderiv ℝ f z (a • T i z) = fderiv ℝ g z (a • T i z) := by
  let c : ℝ → X := fun t => rot i a t z
  have hc : c 0 = z := rot_zero i a z
  have h (u : F) (hu : DifferentiableAt ℝ u z) :
      HasDerivAt (u ∘ c) (fderiv ℝ u z (a • T i z)) 0 := by
    have hu' : HasFDerivAt u (fderiv ℝ u z) (c 0) := by rw [hc]; exact hu.hasFDerivAt
    exact hu'.comp_hasDerivAt 0 (rot_deriv_at_zero i a z)
  have he' : f ∘ c = g ∘ c := funext fun t => he (rot_mem i a ha t hz)
  exact (he' ▸ h f hf : HasDerivAt (g ∘ c) (fderiv ℝ f z (a • T i z)) 0).unique (h g hg)

theorem L_congr_at (i : Bool) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : Set.EqOn f g U) (hz : z ∈ U) : L i f z = L i g z := by
  have ht := directional_congr i 1 norm_one hf hg he hz
  rw [one_smul] at ht
  rw [L, L, ht, directional_congr i I norm_I hf hg he hz]

theorem B_congr_at (i : Bool) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : Set.EqOn f g U) (hz : z ∈ U) : B i f z = B i g z := by
  have ht := directional_congr i 1 norm_one hf hg he hz
  rw [one_smul] at ht
  rw [B_eq i hf, B_eq i hg, ht, directional_congr i I norm_I hf hg he hz]

theorem L_congr (i : Bool) (hf : Smooth f) (hg : Smooth g)
    (he : Set.EqOn f g U) (hz : z ∈ U) : L i f z = L i g z :=
  L_congr_at i (hf.diff hz) (hg.diff hz) he hz

theorem B_congr (i : Bool) (hf : Smooth f) (hg : Smooth g)
    (he : Set.EqOn f g U) (hz : z ∈ U) : B i f z = B i g z :=
  B_congr_at i (hf.diff hz) (hg.diff hz) he hz

theorem Smooth.lap (hf : Smooth f) : Smooth (lap f) :=
  ((hf.L false).B false).neg.sub ((hf.L true).B true)

theorem lap_congr (hf : Smooth f) (hg : Smooth g)
    (he : Set.EqOn f g U) (hz : z ∈ U) : lap f z = lap g z := by
  have hh (i : Bool) := B_congr i (hf.L i) (hg.L i) (fun _ hx => L_congr i hf hg he hx) hz
  rw [lap, lap, hh false, hh true]

theorem lap_add (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    lap (f+g) z = lap f z + lap g z := by
  have hh (i : Bool) := B_congr i ((hf.add hg).L i) ((hf.L i).add (hg.L i))
    (fun _ hx => L_add i hf hg hx) hz
  rw [lap, lap, lap, hh false, hh true, B_add false (hf.L false) (hg.L false) hz,
    B_add true (hf.L true) (hg.L true) hz]
  ring

theorem lap_sub (hf : Smooth f) (hg : Smooth g) (hz : z ∈ U) :
    lap (f-g) z = lap f z - lap g z := by
  have hh (i : Bool) := B_congr i ((hf.sub hg).L i) ((hf.L i).sub (hg.L i))
    (fun _ hx => L_sub i hf hg hx) hz
  rw [lap, lap, lap, hh false, hh true, B_sub false (hf.L false) (hg.L false) hz,
    B_sub true (hf.L true) (hg.L true) hz]
  ring

theorem lap_smul (c : ℂ) (hf : Smooth f) (hz : z ∈ U) :
    lap (c • f) z = c * lap f z := by
  have hh (i : Bool) := B_congr i ((hf.smul c).L i) ((hf.L i).smul c)
    (fun _ hx => L_smul i c hf hx) hz
  rw [lap, lap, hh false, hh true, B_smul false c (hf.L false) hz,
    B_smul true c (hf.L true) hz]
  ring

theorem lap_neg (hf : Smooth f) (hz : z ∈ U) : lap (-f) z = -lap f z := by
  simpa using lap_smul (-1) hf hz

private theorem complex_weight (t : ℝ) (ψ : X → ℝ) :
    (fun x => (Real.exp (-t * ψ x) : ℂ)) =
      (fun x => Complex.exp (((-t:ℂ) • cplx ψ) x)) := by
  funext x
  simp [Complex.ofReal_exp, cplx]

theorem Smooth.weight (t : ℝ) (hψ : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) :
    Smooth (fun x => (Real.exp (-t * ψ x) : ℂ)) := by
  rw [complex_weight]
  exact ((Smooth.cplx hψ).smul _).exp

theorem L_weight (i : Bool) (t : ℝ) (hψ : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (hz : z ∈ U) :
    L i (fun x => (Real.exp (-t * ψ x) : ℂ)) z =
      (-t:ℂ) * (Real.exp (-t * ψ z) : ℂ) * L i (cplx ψ) z := by
  rw [complex_weight, L_exp i ((Smooth.cplx hψ).smul _) hz, L_smul i _ (Smooth.cplx hψ) hz,
    ← show (Real.exp (-t * ψ z) : ℂ) = _ from congrFun (complex_weight t ψ) z]
  ring

theorem B_weight (i : Bool) (t : ℝ) (hψ : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (hz : z ∈ U) :
    B i (fun x => (Real.exp (-t * ψ x) : ℂ)) z =
      (-t:ℂ) * (Real.exp (-t * ψ z) : ℂ) * B i (cplx ψ) z := by
  rw [complex_weight, B_exp i ((Smooth.cplx hψ).smul _) hz, B_smul i _ (Smooth.cplx hψ) hz,
    ← show (Real.exp (-t * ψ z) : ℂ) = _ from congrFun (complex_weight t ψ) z]
  ring

theorem B_cplx (i : Bool) (ψ : X → ℝ) (z : X) :
    B i (cplx ψ) z = conj (L i (cplx ψ) z) := by
  simp [B, cplx]
  rfl

end Lee.Phase.Wt

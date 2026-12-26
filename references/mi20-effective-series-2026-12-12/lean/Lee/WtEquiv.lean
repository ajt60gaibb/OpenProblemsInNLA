import Lee.WtDiff

/-!
The tangential derivative L increases a circle weight by two.
Its conjugate B decreases the same weight by two. We use equivariance
on U only, via equality of tangential derivatives of restrictions.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ContDiff ComplexConjugate

variable {u v : F} {n : ℕ} {a b : ℂ} {z : X}

theorem Equiv.add (hu : Equiv n u) (hv : Equiv n v) : Equiv n (u + v) := by
  intro a b ha hb z hz
  simp only [Pi.add_apply, hu a b ha hb z hz, hv a b ha hb z hz, mul_add]

theorem Equiv.sub (hu : Equiv n u) (hv : Equiv n v) : Equiv n (u - v) := by
  intro a b ha hb z hz
  simp only [Pi.sub_apply, hu a b ha hb z hz, hv a b ha hb z hz, mul_sub]

theorem Equiv.smul (hu : Equiv n u) (c : ℂ) : Equiv n (c • u) := by
  intro a b ha hb z hz
  simp only [Pi.smul_apply, smul_eq_mul, hu a b ha hb z hz]
  ring

theorem Equiv.neg (hu : Equiv n u) : Equiv n (-u) := by
  intro a b ha hb z hz
  simp only [Pi.neg_apply, hu a b ha hb z hz, mul_neg]

theorem Equiv.zero (n : ℕ) : Equiv n 0 := by
  intro a b ha hb z hz
  simp

theorem smul_mem_U (ha : ‖a‖=1) (hb : ‖b‖=1) (hz : z ∈ U) :
    (a • z.1,b • z.2) ∈ U := by
  simpa only [U, Set.mem_ofPred, Prod.smul_fst, Prod.smul_snd, norm_smul, ha, hb, one_mul] using hz

private def phase (a b : ℂ) : X →L[ℝ] X :=
  (a • (ContinuousLinearMap.fst ℝ V V)).prod (b • (ContinuousLinearMap.snd ℝ V V))

private theorem phase_apply (a b : ℂ) (z : X) : phase a b z = (a • z.1,b • z.2) := rfl

private theorem phase_smul (a b c : ℂ) (z : X) :
    phase a b (c • z) = c • phase a b z := by
  simp only [phase_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
  rw [smul_comm a c, smul_comm b c]

private theorem unit_phase (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj', ha]
  simp

private theorem phase_J (ha : ‖a‖ = 1) (w : V) :
    a • J w = a^2 • J (a • w) := by
  have he : J (a • w) = conj a • J w := by
    simp [J, Prod.smul_mk]
  rw [he, ← mul_smul, pow_two, mul_assoc, unit_phase ha, mul_one]

private theorem phase_T (i : Bool) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z : X) :
    phase a b (T i z) = (if i then b^2 else a^2) • T i (phase a b z) := by
  cases i
  · simp [phase_apply, T, Prod.smul_mk, ← phase_J ha]
  · simp [phase_apply, T, Prod.smul_mk, ← phase_J hb]

private theorem smulReal (r : ℝ) (v : X) : (r:ℂ) • v = r • v := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul]

private theorem antiPart (D : X →L[ℝ] ℂ) (v : X) (c : ℂ) :
    (D (c • v) + I * D (I • (c • v))) / 2 =
    conj c * ((D v + I * D (I • v)) / 2) := by
  have h (r s : ℝ) :
      D (((r:ℂ) + (s:ℂ) * I) • v) + I * D (I • (((r:ℂ) + (s:ℂ) * I) • v)) =
      conj ((r:ℂ) + (s:ℂ) * I) * (D v + I * D (I • v)) := by
    rw [add_smul, mul_smul, smulReal, smulReal, smul_add, smul_comm I r,
      smul_comm I s, ← mul_smul I I, I_mul_I, neg_one_smul]
    simp only [map_add, map_neg, map_smul, Complex.real_smul, map_mul, conj_ofReal, conj_I]
    ring_nf
    simp only [I_sq]
    ring
  rw [← mul_div_assoc]
  congr 1
  simpa only [Complex.re_add_im] using h c.re c.im

private theorem phase_L (i : Bool) (hu : Smooth u) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hz : z ∈ U) :
    L i (u ∘ phase a b) z = conj (if i then b^2 else a^2) * L i u (phase a b z) := by
  have hd : DifferentiableAt ℝ u (phase a b z) := hu.diff (smul_mem_U ha hb hz)
  have he : fderiv ℝ (u ∘ phase a b) z =
      (fderiv ℝ u (phase a b z)).comp (phase a b) := by
    rw [fderiv_comp _ hd (phase a b).differentiableAt, ContinuousLinearMap.fderiv]
  unfold L
  simp only [he, ContinuousLinearMap.comp_apply, phase_smul, phase_T i ha hb]
  exact antiPart _ _ _

private theorem unit_sq (i : Bool) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    (if i then b^2 else a^2) * conj (if i then b^2 else a^2) = 1 := by
  apply unit_phase
  cases i <;> simp [norm_pow,ha,hb]


/-- A fixed pair of phases can have an arbitrary weight for the input. -/
theorem L_scales (i : Bool) {c : ℂ} (hu : Smooth u)
    (ha : ‖a‖=1) (hb : ‖b‖=1)
    (he : ∀ z ∈ U, u (a • z.1,b • z.2) = c * u z) (hz : z ∈ U) :
    L i u (a • z.1,b • z.2) = c * (if i then b^2 else a^2) * L i u z := by
  have h : Smooth (u ∘ phase a b) := fun z hz =>
    (hu (phase a b z) (smul_mem_U ha hb hz)).comp z (phase a b).contDiff.contDiffAt
  have eq : Set.EqOn (u ∘ phase a b) (c • u) U := fun z hz => he z hz
  have hL := L_congr i h (hu.smul c) eq hz
  rw [phase_L i hu ha hb hz, L_smul i c hu hz] at hL
  let d := if i then b^2 else a^2
  calc
    _ = d * (conj d * L i u (phase a b z)) := by
      rw [← mul_assoc, show d * conj d = 1 from unit_sq i ha hb, one_mul, phase_apply]
    _ = d * (c * L i u z) := congrArg (d * ·) hL
    _ = _ := by dsimp only [d]; ring

theorem B_scales (i : Bool) {c : ℂ} (hu : Smooth u)
    (ha : ‖a‖=1) (hb : ‖b‖=1)
    (he : ∀ z ∈ U, u (a • z.1,b • z.2) = c * u z) (hz : z ∈ U) :
    B i u (a • z.1,b • z.2) = c * conj (if i then b^2 else a^2) * B i u z := by
  have h : ∀ z ∈ U, conj (u (a • z.1,b • z.2)) = conj c * conj (u z) := by
    intro z hz
    rw [he z hz, map_mul]
  unfold B
  rw [L_scales i hu.conj ha hb h hz]
  simp only [map_mul, starRingEnd_self_apply]

theorem equiv_L (i : Bool) {n : ℕ} {u : F} (hu : Smooth u) (he : Equiv n u)
    (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (z : X) (hz : z ∈ U) :
    L i u (a • z.1,b • z.2) = a^n * b^n * (if i then b^2 else a^2) * L i u z :=
  L_scales i hu ha hb (he a b ha hb) hz

theorem equiv_B (i : Bool) {n : ℕ} {u : F} (hu : Smooth u) (he : Equiv n u)
    (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (z : X) (hz : z ∈ U) :
    B i u (a • z.1,b • z.2) = a^n * b^n * conj (if i then b^2 else a^2) * B i u z :=
  B_scales i hu ha hb (he a b ha hb) hz

theorem equiv_B_L (i : Bool) {n : ℕ} {u : F} (hu : Smooth u) (he : Equiv n u) :
    Equiv n (B i (L i u)) := by
  intro a b ha hb z hz
  rw [B_scales i (hu.L i) ha hb (equiv_L i hu he a b ha hb) hz, mul_assoc (a^n*b^n),
    unit_sq i ha hb, mul_one]

theorem equiv_lap {n : ℕ} {u : F} (hu : Smooth u) (he : Equiv n u) : Equiv n (lap u) :=
  (equiv_B_L false hu he).neg.sub (equiv_B_L true hu he)

theorem equiv_BL (i : Bool) {n : ℕ} {u ψ : F} (hu : Smooth u) (he : Equiv n u)
    (hp : Smooth ψ) (he' : Equiv 0 ψ) : Equiv n (B i ψ * L i u) := by
  intro a b ha hb z hz
  simp only [Pi.mul_apply, equiv_B i hp he' a b ha hb z hz, pow_zero, one_mul,
    equiv_L i hu he a b ha hb z hz]
  calc
    _ = (if i then b^2 else a^2) * conj (if i then b^2 else a^2) *
        (a^n * b^n * (B i ψ z * L i u z)) := by ring
    _ = _ := by rw [unit_sq i ha hb, one_mul]

end Lee.Phase.Wt

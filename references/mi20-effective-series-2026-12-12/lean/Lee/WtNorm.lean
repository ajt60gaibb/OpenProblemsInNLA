import Lee.WtCore
import Lee.WtCompact
import Lee.WtDiff

/-! Bounds in the family of weighted Hilbert norms used in the deformation. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory
open scoped ContDiff ComplexConjugate

variable {μ : Measure X} [IsProbabilityMeasure μ]
  {ψ : X → ℝ} {u v : F} {s t : ℝ} {z : X} {n : ℕ}

theorem sq_pos (μ : Measure X) (ψ : X → ℝ) (s : ℝ) (v : F) : 0 ≤ Sq μ ψ s v := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem sq_ext (hs : ∀ᵐ z ∂μ, z ∈ U) (ψ : X → ℝ) (t : ℝ)
    (h : Set.EqOn u v U) : Sq μ ψ t u = Sq μ ψ t v := by
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [h hx]

theorem sq_uniform (hs : ∀ᵐ z ∂μ, z ∈ U) (ψ : X → ℝ) {δ : ℝ}
    (h : ∀ x ∈ U, ‖u x‖ ≤ δ) : Sq μ ψ 0 u ≤ δ ^ 2 := by
  have hc : (∫ _x : X, δ^2 ∂μ) = δ^2 := by simp
  unfold Sq
  refine le_trans ?_ hc.le
  refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
  · filter_upwards with x
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · filter_upwards [hs] with x hx
    simpa using pow_le_pow_left₀ (norm_nonneg (u x)) (h x hx) 2

theorem sq_coercive (hs : ∀ᵐ z ∂μ, z ∈ U) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (s t : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ u : F, Smooth u → Sq μ ψ t u ≤ C * Sq μ ψ s u := by
  have hψ : ContinuousOn ψ U := fun z hz => (hp z hz).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun x => Real.exp ((s-t) * ψ x)) U :=
    (continuousOn_const.mul hψ).rexp
  obtain ⟨C,hC⟩ := compact_U.exists_bound_of_continuousOn hc
  refine ⟨|C|+1, by positivity, ?_⟩
  intro u hu
  have hcu : ContinuousOn (fun z => Real.exp (-s * ψ z) * ‖u z‖ ^ 2) U :=
    (continuousOn_const.mul hψ).rexp.mul (hu.continuousOn.norm.pow 2)
  have hi := hcu.integrableOn_compact (μ := μ) compact_U
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi
  unfold Sq
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · filter_upwards with x
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · filter_upwards [hs] with x hx
    have hc' : Real.exp ((s-t) * ψ x) ≤ |C|+1 := by
      have hh := hC x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hh
      linarith [le_abs_self C]
    rw [show -t * ψ x = (s-t) * ψ x + -s * ψ x by ring, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_right hc' (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

theorem A_zero (ψ : X → ℝ) (s : ℝ) : A ψ s 0 = 0 := by
  have h (i : Bool) : L i 0 = 0 := by
    funext x
    exact L_const i 0 x
  have hb (i : Bool) : B i 0 = 0 := by
    funext x
    exact B_const i 0 x
  simp [A, adj, h, hb]

theorem A_at_zero (ψ : X → ℝ) (v : F) : A ψ 0 v = lap v := by
  funext z
  simp [A,adj,lap,sub_eq_add_neg]

theorem A_add_eq (ψ : X → ℝ) (s : ℝ) (hu : Smooth u) (hv : Smooth v) (hz : z ∈ U) :
    A ψ s (u+v) z = A ψ s u z + A ψ s v z := by
  have h (i : Bool) : B i (L i (u+v)) z = B i (L i u) z + B i (L i v) z := by
    rw [B_congr i ((hu.add hv).L i) ((hu.L i).add (hv.L i))
      (fun x hx => L_add i hu hv hx) hz, B_add i (hu.L i) (hv.L i) hz]
  simp only [A, adj, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    h, L_add _ hu hv hz]
  ring

theorem A_smul_eq (ψ : X → ℝ) (s : ℝ) (a : ℂ) (hu : Smooth u) (hz : z ∈ U) :
    A ψ s (a • u) z = a * A ψ s u z := by
  have h (i : Bool) : B i (L i (a • u)) z = a * B i (L i u) z := by
    rw [B_congr i ((hu.smul a).L i) ((hu.L i).smul a)
      (fun x hx => L_smul i a hu hx) hz, B_smul i a (hu.L i) hz]
  simp only [A, adj, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    h, L_smul _ a hu hz]
  ring

theorem homog_zero (n : ℕ) : homog (0 : Coeff n) = 0 := by
  funext z
  simp [homog]

theorem homog_add (G H : Coeff n) : homog (G+H) = homog G + homog H := by
  funext z
  simp [homog,add_mul, Finset.sum_add_distrib]

theorem homog_smul (a : ℂ) (G : Coeff n) : homog (a • G) = a • homog G := by
  funext z
  simp [homog,mul_assoc,Finset.mul_sum]

private theorem grad_var {s t M : ℝ} {u v a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hst : |s-t| * M ≤ 1/8) :
    ‖((s:ℂ)-t)*(a*u+b*v)‖^2 ≤ (1/32:ℝ)*(‖u‖^2+‖v‖^2) := by
  have h : ‖((s:ℂ)-t)*(a*u+b*v)‖ ≤ (1/8:ℝ)*(‖u‖+‖v‖) := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |s-t| * (M * ‖u‖ + M * ‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (norm_add_le _ _).trans
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      _ ≤ _ := by
        rw [← mul_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hst (by positivity)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

theorem A_diff_bound (hs : ∀ᵐ z ∂μ, z ∈ U)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) :
    ∃ M : ℝ, 0 < M ∧ ∀ s t : ℝ, |s-t| * M ≤ 1/8 → ∀ u : F, Smooth u →
      Sq μ ψ s (A ψ s u - A ψ t u) ≤ (1/32:ℝ) * Energy μ ψ s u := by
  obtain ⟨M₁,h₁⟩ := compact_U.exists_bound_of_continuousOn
    (((Smooth.cplx hp).B false).continuousOn)
  obtain ⟨M₂,h₂⟩ := compact_U.exists_bound_of_continuousOn
    (((Smooth.cplx hp).B true).continuousOn)
  let M := |M₁| + |M₂| + 1
  refine ⟨M, by unfold M; positivity, ?_⟩
  intro s t hst u hu
  have hi (i : Bool) :
      Integrable (fun z => Real.exp (-s * ψ z) * ‖L i u z‖^2) μ := by
    have hψ : ContinuousOn ψ U := fun z hz => (hp z hz).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun z => Real.exp (-s * ψ z) * ‖L i u z‖^2) U :=
      (continuousOn_const.mul hψ).rexp.mul ((hu.L i).continuousOn.norm.pow 2)
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] using
      hc.integrableOn_compact (μ := μ) compact_U
  unfold Energy Sq
  rw [← integral_add (hi false) (hi true), ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (((hi false).add (hi true)).const_mul _) ?_
  · filter_upwards with x
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · filter_upwards [hs] with x hx
    have ha : ‖B false (cplx ψ) x‖ ≤ M := by
      unfold M
      linarith [h₁ x hx, le_abs_self M₁, abs_nonneg M₂]
    have hb : ‖B true (cplx ψ) x‖ ≤ M := by
      unfold M
      linarith [h₂ x hx, le_abs_self M₂, abs_nonneg M₁]
    have he : (A ψ s u - A ψ t u) x =
        ((s:ℂ)-t) * (B false (cplx ψ) x * L false u x + B true (cplx ψ) x * L true u x) := by
      simp only [A, adj, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.mul_apply, smul_eq_mul]
      ring
    rw [he, ← mul_add, mul_left_comm (1/32:ℝ)]
    exact mul_le_mul_of_nonneg_left (grad_var ha hb hst) (Real.exp_pos _).le

end Lee.Phase.Wt

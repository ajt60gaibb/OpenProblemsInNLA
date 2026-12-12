import Lee.WaBounds
import Lee.WcCutoff

/-! Applying the weighted polynomial estimate to the cutoff on the two spheres. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory
open scoped ContDiff

variable {H : ℕ} {u : F} {f : ℂ × ℂ → ℂ} {ψ : X → ℝ}
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem cutoff_cost (hH : 4 ≤ H) (hμ : ∀ᵐ z ∂μ, z ∈ U)
    (hψ : ∀ z ∈ U, patch H z → ¬ innerPatch H z →
      ‖liftFn (deg H) f z‖^2 * ((1+pad H)^k H)^2 ≤ Real.exp (ψ z))
    (hu : ∀ i : Bool, ∀ z ∈ U, L i u z ≠ 0 → patch H z ∧ ¬innerPatch H z ∧
        ‖L i u z‖ ≤ 10 / pad H * ‖liftFn (deg H) f z‖) (i : Bool) :
    Sq μ ψ 1 (L i u) ≤ (10/pad H)^2 / ((1+pad H)^k H)^2 := by
  have hs := pad_pos hH
  let c := (10/pad H)^2 / ((1+pad H)^k H)^2
  have h : ∀ᵐ z ∂μ, Real.exp (-1 * ψ z) * ‖L i u z‖^2 ≤ c := by
    filter_upwards [hμ] with z hz
    by_cases h0 : L i u z = 0
    · rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      unfold c
      positivity
    obtain ⟨hp,ho,hb⟩ := hu i z hz h0
    have hc := hψ z hz hp ho
    unfold c
    rw [neg_one_mul, Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow] at hb'
    refine (mul_le_mul_of_nonneg_right hb' (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
  have he := integral_mono_of_nonneg
    (f := fun z => Real.exp (-1 * ψ z) * ‖L i u z‖^2)
    (ae_of_all μ fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (integrable_const c) h
  rw [integral_const, probReal_univ, one_smul] at he
  exact he

theorem small_error (est : WeightedEstimate) (hH : 4 ≤ H)
    (hμ : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hψ : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (he : Equiv 0 (cplx ψ))
    (hc : Curved (deg H) ψ)
    (hl : ∀ z ∈ U, patch H z → ¬ innerPatch H z →
      ‖liftFn (deg H) f z‖^2 * ((1+pad H)^k H)^2 ≤ Real.exp (ψ z))
    (hf : AnalyticOnNhd ℂ f (ClosedBi H)) :
    ∃ (u : F) (G : Coeff (deg H)), Smooth u ∧
      (∀ z ∈ U, innerPatch H z → u z = liftFn (deg H) f z) ∧
      1000 * Sq μ ψ 1 (u - homog G) < (1 / (k H:ℝ) / 64)^8 := by
  have hs := pad_pos hH
  obtain ⟨u,hu,hu',hu₁,hu₂⟩ := cutoff hH hf
  obtain ⟨G,hG⟩ := est μ hμ hi (deg H) ψ u hψ he hc hu hu'
    (1 / ((1+pad H)^k H)^2) (by positivity)
  refine ⟨u,G,hu,hu₁,lt_of_le_of_lt ?_ (numerical hH)⟩
  have h₁ := cutoff_cost hH hμ hl hu₂ false
  have h₂ := cutoff_cost hH hμ hl hu₂ true
  unfold Energy at hG
  refine (mul_le_mul_of_nonneg_left
    (hG.trans (add_le_add_left (add_le_add h₁ h₂) _)) (by norm_num : (0:ℝ) ≤ 1000)).trans_eq ?_
  ring

end Lee.Phase.Wt

import Lee.WtPerturb
import Lee.WtSteps
import Lee.WtBase

/-!
The compact weighted estimate for the bidisk, proved by continuing a dense
range from weight one to exp(-ψ). Every iteration is finite. We do not need
a choice of weak derivative or an elliptic regularity theorem.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory
open scoped ContDiff

variable {μ : Measure X} [IsProbabilityMeasure μ]
  {ψ : X → ℝ} {u : F} {s t : ℝ} {n : ℕ}

omit [IsProbabilityMeasure μ] in
private theorem contract_many (hs : ∀ᵐ z ∂μ, z ∈ U)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (hp' : Equiv 0 (cplx ψ))
    (hstep : ∀ w : F, Nice n w → ∃ (v : F) (G : Coeff n), Nice n v ∧
      Sq μ ψ s (w - (A ψ t v + homog G)) ≤ 1/2 * Sq μ ψ s w)
    (hu : Nice n u) (k : ℕ) :
    ∃ (v : F) (G : Coeff n), Nice n v ∧
      Sq μ ψ s (u - (A ψ t v + homog G)) ≤ (1/2)^k * Sq μ ψ s u := by
  induction k with
  | zero =>
    exact ⟨0,0,⟨Smooth.zero, Equiv.zero n⟩, by simp [A_zero, homog_zero]⟩
  | succ k ih =>
    obtain ⟨v,G,hv,he⟩ := ih
    let r := u - (A ψ t v + homog G)
    have hr : Nice n r := hu.sub ((hv.op hp hp' t).add (Nice.homog G))
    obtain ⟨w,H,hw,hc⟩ := hstep r hr
    refine ⟨v+w,G+H,hv.add hw,?_⟩
    have eq : Set.EqOn (u - (A ψ t (v+w) + homog (G+H))) (r - (A ψ t w + homog H)) U := by
      intro z hz
      simp only [r, Pi.sub_apply, Pi.add_apply, A_add_eq ψ t hv.1 hw.1 hz, homog_add]
      abel
    rw [sq_ext hs ψ s eq, pow_succ', mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem dense_step (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (hp' : Equiv 0 (cplx ψ))
    (hc : Curved n ψ) (hs' : s ∈ Set.Icc (0:ℝ) 1) (hd : DenseAt μ n ψ s)
    (hpert : ∀ v : F, Smooth v →
      Sq μ ψ s (A ψ s v - A ψ t v) ≤ (1/32:ℝ) * Energy μ ψ s v) :
    DenseAt μ n ψ t := by
  intro u hu ε he
  obtain ⟨C,hC,hc'⟩ := sq_coercive hs hp s t
  obtain ⟨k,hk⟩ := iter_count (sq_pos μ ψ s u) (div_pos he hC)
  obtain ⟨v,G,hv,hbound⟩ := contract_many hs hp hp'
    (fun _ hw => contract_step hs hi hp hc hs' hd hpert hw) hu k
  refine ⟨v,G,hv,?_⟩
  apply lt_of_le_of_lt (hc' _ (hu.1.sub ((hv.1.A hp t).add (smooth_homog G))))
  rw [mul_comm, ← lt_div_iff₀ hC]
  exact hbound.trans_lt hk

/-- An elementary weighted polynomial estimate on the product of two unit
spheres. The measure can be any invariant probability supported on that set. -/
theorem weighted : WeightedEstimate := by
  intro μ hprob hs hi n ψ u hp hp' hc hu hu' ε he
  obtain ⟨M,hM,hpert⟩ := A_diff_bound hs hp
  have hd := dense_one_of_step (dense_zero hs n ψ) hM (fun s t hs' hst hd =>
    dense_step hs hi hp hp' hc hs' hd (hpert s t hst))
  exact estimate_of_dense hs hi hp hc hd ⟨hu,hu'⟩ he

end Lee.Phase.Wt

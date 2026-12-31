import NLA.TR21.Fiber
import NLA.TR21.GroupTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Convex.Integral

/-! Symmetrization using the product law of two independent copies. -/

open scoped BigOperators
open Finset MeasureTheory

namespace NLA.Statements.TR21

variable {r : ℕ} {n : Fin r → ℕ}

noncomputable def DifferenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map fun z : ℝ × ℝ ↦ z.1 - z.2

instance {μ : Measure ℝ} [IsProbabilityMeasure μ] : IsProbabilityMeasure (DifferenceLaw μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem symmetric_differenceLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    SymmetricLaw (DifferenceLaw μ) := by
  unfold DifferenceLaw SymmetricLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have heq : (Neg.neg ∘ fun z : ℝ × ℝ ↦ z.1 - z.2) =
      (fun z : ℝ × ℝ ↦ z.1 - z.2) ∘ Prod.swap := by
    funext z
    simp
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.prod_swap]

theorem integrable_differenceLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    Integrable (fun z : ℝ ↦ z) (DifferenceLaw μ) := by
  rw [DifferenceLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (hμ.comp_fst μ).sub (hμ.comp_snd μ)

theorem map_sub_tensorLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ((TensorLaw r n μ).prod (TensorLaw r n μ)).map
      (fun p : Tensor r n × Tensor r n ↦ p.1 - p.2) = TensorLaw r n (DifferenceLaw μ) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (TensorIndex r n)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (TensorIndex r n)
    (fun _ ↦ μ) (fun _ ↦ μ)
  unfold TensorLaw
  rw [← he.map_eq, Measure.map_map (by fun_prop) e.measurable]
  change (Measure.pi (fun _ : TensorIndex r n ↦ μ.prod μ)).map
    (fun t : TensorIndex r n → ℝ × ℝ ↦ fun i ↦ (t i).1 - (t i).2) = _
  exact Measure.pi_map_pi (f := fun (_ : TensorIndex r n) (z : ℝ × ℝ) ↦ z.1 - z.2)
    (fun _ ↦ Measurable.aemeasurable (by fun_prop))

theorem fiberNorm_sub_le (t u : Tensor r n) (j : Fin r) (i : TensorIndex r n) :
    FiberNorm (t - u) j i ≤ FiberNorm t j i + FiberNorm u j i := by
  let f : Fin (n j) → ℝ := fun a ↦ t (Function.update i j a)
  let g : Fin (n j) → ℝ := fun a ↦ u (Function.update i j a)
  let A := Real.sqrt (∑ a, f a ^ 2)
  let B := Real.sqrt (∑ a, g a ^ 2)
  have hA : A ^ 2 = ∑ a, f a ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB : B ^ 2 = ∑ a, g a ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  change Real.sqrt (∑ a, (f a - g a) ^ 2) ≤ A + B
  apply (Real.sqrt_le_iff).2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : ∑ a, f a * (-g a) ≤ A * B := by
    simpa only [neg_sq] using Real.sum_mul_le_sqrt_mul_sqrt univ f (fun a ↦ -g a)
  have hexpand : (∑ a, (f a - g a) ^ 2) =
      (∑ a, f a ^ 2) + (∑ a, g a ^ 2) + 2 * ∑ a, f a * (-g a) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  change (∑ a, (f a - g a) ^ 2) ≤ (A + B) ^ 2
  rw [hexpand, ← hA, ← hB]
  nlinarith

theorem fiberMaximum_sub_le (hn : ∀ j, 0 < n j)
    (t u : Tensor r n) (j : Fin r) :
    FiberMaximum (t - u) j ≤ FiberMaximum t j + FiberMaximum u j :=
  fiberMaximum_le hn fun i ↦ (fiberNorm_sub_le t u j i).trans
    (add_le_add (fiberNorm_le_fiberMaximum t j i) (fiberNorm_le_fiberMaximum u j i))

theorem integral_fiberMaximum_le_fiberScale (μ : Measure ℝ) (j : Fin r) :
    (∫ t : Tensor r n, FiberMaximum t j ∂TensorLaw r n μ) ≤ FiberScale r n μ := by
  let f (k : Fin r) := ∫ t : Tensor r n, FiberMaximum t k ∂TensorLaw r n μ
  have hset : {y : ℝ | ∃ k : Fin r, y = f k} = Set.range f := by
    ext y
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
  change f j ≤ sSup {y : ℝ | ∃ k : Fin r, y = f k}
  rw [hset]
  exact le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self j)

theorem fiberScale_differenceLaw_le (hr : 0 < r) (hn : ∀ j, 0 < n j)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    FiberScale r n (DifferenceLaw μ) ≤ 2 * FiberScale r n μ := by
  let P := TensorLaw r n μ
  have : IsProbabilityMeasure P := by unfold P TensorLaw; infer_instance
  let j₀ : Fin r := ⟨0, hr⟩
  unfold FiberScale
  refine csSup_le ⟨_, j₀, rfl⟩ ?_
  rintro y ⟨j, rfl⟩
  change (∫ t : Tensor r n, FiberMaximum t j ∂TensorLaw r n (DifferenceLaw μ)) ≤ _
  rw [← map_sub_tensorLaw, integral_map (by fun_prop) (continuous_fiberMaximum j).aestronglyMeasurable]
  have h₁ := (integrable_fiberMaximum hn hμ j).comp_fst (ν := P)
  have h₂ := (integrable_fiberMaximum hn hμ j).comp_snd (μ := P)
  have hsub : Integrable (fun p : Tensor r n × Tensor r n ↦ FiberMaximum (p.1 - p.2) j) (P.prod P) := by
    change Integrable ((fun t : Tensor r n ↦ FiberMaximum t j) ∘
      (fun p : Tensor r n × Tensor r n ↦ p.1 - p.2)) (P.prod P)
    rw [← integrable_map_measure (continuous_fiberMaximum j).aestronglyMeasurable
      (by fun_prop), map_sub_tensorLaw]
    exact integrable_fiberMaximum hn (integrable_differenceLaw hμ) j
  refine (integral_mono hsub (h₁.add h₂) (fun p ↦ fiberMaximum_sub_le hn p.1 p.2 j)).trans ?_
  change (∫ p : Tensor r n × Tensor r n, FiberMaximum p.1 j + FiberMaximum p.2 j ∂P.prod P) ≤
    2 * FiberScale r n μ
  rw [integral_add h₁ h₂, integral_fun_fst (fun t : Tensor r n ↦ FiberMaximum t j),
    integral_fun_snd (fun t : Tensor r n ↦ FiberMaximum t j)]
  simp only [probReal_univ, one_smul]
  exact (two_mul _).symm.trans_le (mul_le_mul_of_nonneg_left (integral_fiberMaximum_le_fiberScale μ j) (by norm_num))

theorem contraction_smul (a : ℝ) (t : Tensor r n) (x : ModeVectors n) :
    Contraction (a • t) x = a * Contraction t x := by
  simp only [Contraction, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem convexOn_injectiveNorm (hn : ∀ j, 0 < n j) :
    ConvexOn ℝ Set.univ (InjectiveNorm (n := n)) := by
  refine ⟨convex_univ, ?_⟩
  intro t _ u _ a b ha hb _
  apply injectiveNorm_le hn
  intro x hx
  rw [contraction_add, contraction_smul, contraction_smul, smul_eq_mul, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_contraction_le_injectiveNorm t hx) ha)
    (mul_le_mul_of_nonneg_left (abs_contraction_le_injectiveNorm u hx) hb)

/-- Section 4.1. Conditional Jensen on the product space: fix the first tensor
and average over the second copy, then integrate the resulting inequality. -/
theorem expectedInjectiveNorm_le_differenceLaw (hn : ∀ j, 0 < n j)
    {μ : Measure ℝ} (hμ : AdmissibleLaw μ) :
    ExpectedInjectiveNorm r n μ ≤ ExpectedInjectiveNorm r n (DifferenceLaw μ) := by
  let _ := hμ.1
  let P := TensorLaw r n μ
  have : IsProbabilityMeasure P := by unfold P TensorLaw; infer_instance
  have hdiff : Integrable (fun p : Tensor r n × Tensor r n ↦ InjectiveNorm (p.1 - p.2)) (P.prod P) := by
    change Integrable (InjectiveNorm ∘ (fun p : Tensor r n × Tensor r n ↦ p.1 - p.2)) (P.prod P)
    rw [← integrable_map_measure continuous_injectiveNorm.aestronglyMeasurable
      (by fun_prop), map_sub_tensorLaw]
    exact integrable_injectiveNorm hn (integrable_differenceLaw hμ.2.1)
  unfold ExpectedInjectiveNorm
  rw [← map_sub_tensorLaw, integral_map (by fun_prop) continuous_injectiveNorm.aestronglyMeasurable,
    integral_prod _ hdiff]
  apply integral_mono_ae (integrable_injectiveNorm hn hμ.2.1) hdiff.integral_prod_left
  filter_upwards [hdiff.prod_right_ae] with t ht
  have heval (i : TensorIndex r n) : Integrable (fun u : Tensor r n ↦ u i) P :=
    integrable_eval (μ := fun _ : TensorIndex r n ↦ μ) hμ.2.1
  have hu : Integrable (fun u : Tensor r n ↦ u) P := Integrable.of_eval heval
  have hmean : (∫ u : Tensor r n, t - u ∂P) = t := by
    rw [integral_sub (integrable_const t) hu, integral_const, probReal_univ, one_smul]
    funext i
    rw [Pi.sub_apply, eval_integral (f := fun u : Tensor r n ↦ u) heval i]
    change t i - (∫ u : Tensor r n, u i ∂TensorLaw r n μ) = t i
    rw [TensorLaw, integral_eval, hμ.2.2, sub_zero]
  have hj := (convexOn_injectiveNorm hn).map_integral_le continuous_injectiveNorm.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    ((integrable_const t).sub hu) ht
  change InjectiveNorm (∫ u : Tensor r n, t - u ∂P) ≤ _ at hj
  rw [hmean] at hj
  exact hj

end NLA.Statements.TR21

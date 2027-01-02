import NLA.TR21.Symmetrization
import NLA.TR21.Truncation

/-! Reduction from arbitrary integrable entries to bounded symmetric entries. -/

open scoped BigOperators
open Finset MeasureTheory

namespace NLA.Statements.TR21

variable {r : ℕ} {n : Fin r → ℕ}

noncomputable def ClippedLaw (b : ℝ) (μ : Measure ℝ) : Measure ℝ := μ.map (clipAt b)

instance {b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] : IsProbabilityMeasure (ClippedLaw b μ) :=
  Measure.isProbabilityMeasure_map (measurable_clipAt b).aemeasurable

theorem symmetric_clippedLaw {b : ℝ} {μ : Measure ℝ} (hμ : SymmetricLaw μ) :
    SymmetricLaw (ClippedLaw b μ) := by
  unfold SymmetricLaw ClippedLaw
  rw [Measure.map_map (by fun_prop) (measurable_clipAt b)]
  have heq : Neg.neg ∘ clipAt b = clipAt b ∘ Neg.neg := by funext z; simp
  rw [heq, ← Measure.map_map (measurable_clipAt b) (by fun_prop), hμ]

theorem clippedLaw_ae_bound (b : ℝ) (hb : 0 ≤ b) (μ : Measure ℝ) :
    ∀ᵐ z ∂ClippedLaw b μ, |z| ≤ b := by
  unfold ClippedLaw
  rw [ae_map_iff (measurable_clipAt b).aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  exact Filter.Eventually.of_forall (abs_clipAt_le hb)

theorem map_clip_tensorLaw {b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    (TensorLaw r n μ).map (fun t : Tensor r n ↦ fun i ↦ clipAt b (t i)) =
      TensorLaw r n (ClippedLaw b μ) := by
  unfold TensorLaw ClippedLaw
  exact Measure.pi_map_pi (fun _ ↦ (measurable_clipAt b).aemeasurable)

private theorem fiberMaximum_clip_le (hn : ∀ j, 0 < n j) (b : ℝ) (t : Tensor r n)
    (j : Fin r) : FiberMaximum (fun i ↦ clipAt b (t i)) j ≤ FiberMaximum t j := by
  refine fiberMaximum_le hn fun i ↦ le_trans ?_ (fiberNorm_le_fiberMaximum t j i)
  exact Real.sqrt_le_sqrt (sum_le_sum fun a _ ↦ clipAt_sq_le b (t (Function.update i j a)))

private theorem norm_le_fiberMaximum (t : Tensor r n) (j : Fin r) (hn : ∀ j, 0 < n j) :
    ‖t‖ ≤ FiberMaximum t j := by
  apply (pi_norm_le_iff_of_nonneg (fiberMaximum_nonneg hn t j)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (fiberNorm_le_fiberMaximum t j i)
  unfold FiberNorm
  have h := single_le_sum (fun a _ ↦ sq_nonneg (t (Function.update i j a))) (mem_univ (i j))
  rw [Function.update_eq_self] at h
  exact (Real.le_sqrt (abs_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)).mpr
    ((sq_abs _).trans_le h)

private theorem integrable_clipAt (b : ℝ) {μ : Measure ℝ} (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    Integrable (clipAt b) μ := by
  apply hμ.norm.mono' (measurable_clipAt b).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z ↦ by
    simpa only [Real.norm_eq_abs] using
      (sq_le_sq.mp (clipAt_sq_le b z))

private theorem integrable_clippedLaw {b : ℝ} {μ : Measure ℝ}
    (hμ : Integrable (fun z : ℝ ↦ z) μ) : Integrable (fun z : ℝ ↦ z) (ClippedLaw b μ) := by
  unfold ClippedLaw
  exact (integrable_map_measure (by fun_prop) (measurable_clipAt b).aemeasurable).mpr
    (integrable_clipAt b hμ)

private theorem measurable_clipTensor (b : ℝ) :
    Measurable (fun (t : Tensor r n) (i : TensorIndex r n) ↦ clipAt b (t i)) :=
  measurable_pi_lambda _ fun i ↦ (measurable_clipAt b).comp (measurable_pi_apply i)

theorem fiberScale_clippedLaw_le (hr : 0 < r) (hn : ∀ j, 0 < n j) (b : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    FiberScale r n (ClippedLaw b μ) ≤ FiberScale r n μ := by
  unfold FiberScale
  refine csSup_le ⟨_, ⟨0, hr⟩, rfl⟩ ?_
  rintro y ⟨j, rfl⟩
  rw [← map_clip_tensorLaw, integral_map (measurable_clipTensor b).aemeasurable
    (continuous_fiberMaximum j).aestronglyMeasurable]
  have hclip : Integrable ((fun t : Tensor r n ↦ FiberMaximum t j) ∘
      (fun t : Tensor r n ↦ fun i ↦ clipAt b (t i))) (TensorLaw r n μ) := by
    rw [← integrable_map_measure (continuous_fiberMaximum j).aestronglyMeasurable
      (measurable_clipTensor b).aemeasurable, map_clip_tensorLaw]
    exact integrable_fiberMaximum hn (integrable_clippedLaw hμ) j
  exact (integral_mono hclip (integrable_fiberMaximum hn hμ j) (fiberMaximum_clip_le hn b · j)).trans
    (integral_fiberMaximum_le_fiberScale μ j)

/-- The bounded symmetric estimate after absorbing the variance term into the
expected longest fibre and the cutoff. This is the input to the reduction. -/
def BoundedSymmetricComparison : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K : ℝ, 0 < K ∧
    ∀ n : Fin r → ℕ, (∀ j, 2 ≤ n j) →
      ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → SymmetricLaw μ →
        ∀ b : ℝ, 0 ≤ b → (∀ᵐ z ∂μ, |z| ≤ b) →
          ExpectedInjectiveNorm r n μ ≤ K * (2 * b + ((r : ℝ) + 1) * FiberScale r n μ)

theorem expectedInjectiveNorm_le_clippedLaw_add_cutoff
    (hn : ∀ j, 0 < n j) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    let b := 2 * ∫ t : Tensor r n, ‖t‖ ∂TensorLaw r n μ
    ExpectedInjectiveNorm r n μ ≤ ExpectedInjectiveNorm r n (ClippedLaw b μ) + b := by
  dsimp only
  let P := TensorLaw r n μ
  let b := 2 * ∫ t : Tensor r n, ‖t‖ ∂P
  let B (t : Tensor r n) : Tensor r n := fun i ↦ clipAt b (t i)
  let U (t : Tensor r n) : Tensor r n := fun i ↦ tailAt b (t i)
  have hB : Integrable (InjectiveNorm ∘ B) P := by
    rw [← integrable_map_measure continuous_injectiveNorm.aestronglyMeasurable
      (measurable_clipTensor b).aemeasurable, map_clip_tensorLaw]
    exact integrable_injectiveNorm hn (integrable_clippedLaw hμ)
  have hU (i : TensorIndex r n) : Integrable (fun t : Tensor r n ↦ |U t i|) P := by
    refine integrable_comp_eval (i := i) (μ := fun _ : TensorIndex r n ↦ μ)
      (f := fun z ↦ |tailAt b z|) ?_
    apply hμ.norm.mono'
      (continuous_abs.measurable.comp (measurable_tailAt b)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs, Function.comp_apply, abs_abs] using abs_tailAt_le b z
  have hdecomp (t : Tensor r n) : B t + U t = t := by
    funext i
    simp [B, U, tailAt]
  have hpt (t : Tensor r n) : InjectiveNorm t ≤ InjectiveNorm (B t) + ∑ i, |U t i| :=
    (hdecomp t ▸ injectiveNorm_add_le hn (B t) (U t)).trans
      (add_le_add_right (injectiveNorm_le_sum_abs hn (U t)) _)
  have hsum := integrable_finsetSum univ fun i _ ↦ hU i
  have h := integral_mono (integrable_injectiveNorm hn hμ) (hB.add hsum) hpt
  change (∫ t, InjectiveNorm t ∂P) ≤ ∫ t, InjectiveNorm (B t) + ∑ i, |U t i| ∂P at h
  have hbInt : Integrable (fun t ↦ InjectiveNorm (B t)) P := hB
  rw [integral_add hbInt hsum, ← integral_map (measurable_clipTensor b).aemeasurable
    continuous_injectiveNorm.aestronglyMeasurable, map_clip_tensorLaw] at h
  exact h.trans (add_le_add_right (integral_sum_abs_tailAt_le hμ) _)

/-- Given the bounded symmetric comparison, the direct proof yields the
coefficient-one lower bound and the full order-only upper bound. -/
theorem manuscriptQuantitativeBound_of_boundedSymmetricComparison
    (hbdd : BoundedSymmetricComparison) : ManuscriptQuantitativeBound := by
  intro r hr
  obtain ⟨K, hK, hbounded⟩ := hbdd r hr
  refine ⟨2 * (K * (5 + (r : ℝ)) + 2), by positivity, ?_⟩
  intro n hn μ hμ
  let _ := hμ.1
  have hr0 : 0 < r := by omega
  have hn0 (j : Fin r) : 0 < n j := by have := hn j; omega
  refine ⟨fiberScale_le_expectedInjectiveNorm hr0 hn0 hμ.2.1, ?_⟩
  let ν := DifferenceLaw μ
  have hν := integrable_differenceLaw hμ.2.1
  let b := 2 * ∫ t : Tensor r n, ‖t‖ ∂TensorLaw r n ν
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb : b ≤ 2 * FiberScale r n ν := by
    let j : Fin r := ⟨0, hr0⟩
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (integral_mono (integrable_tensor_supNorm hν) (integrable_fiberMaximum hn0 hν j)
      (norm_le_fiberMaximum · j hn0)).trans (integral_fiberMaximum_le_fiberScale ν j)
  have hclip := hbounded n hn (ClippedLaw b ν) inferInstance
    (symmetric_clippedLaw symmetric_differenceLaw) b hb0 (clippedLaw_ae_bound b hb0 ν)
  calc
    _ ≤ ExpectedInjectiveNorm r n ν := expectedInjectiveNorm_le_differenceLaw hn0 hμ
    _ ≤ ExpectedInjectiveNorm r n (ClippedLaw b ν) + b :=
      expectedInjectiveNorm_le_clippedLaw_add_cutoff hn0 hν
    _ ≤ K * (2 * b + ((r : ℝ) + 1) * FiberScale r n (ClippedLaw b ν)) + b :=
      add_le_add_left hclip _
    _ ≤ K * (5 + (r : ℝ)) * FiberScale r n ν + b := by
      rw [mul_assoc K]
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ hK.le
      have hf := fiberScale_clippedLaw_le hr0 hn0 b hν
      linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ (r : ℝ) + 1 by positivity)]
    _ ≤ (K * (5 + (r : ℝ)) + 2) * FiberScale r n ν := by
      rw [add_mul]
      exact add_le_add_right hb _
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (fiberScale_differenceLaw_le hr0 hn0 hμ.2.1) (by positivity)

theorem target_of_boundedSymmetricComparison (hbdd : BoundedSymmetricComparison) : Target := by
  intro r hr
  obtain ⟨C, hC, h⟩ := manuscriptQuantitativeBound_of_boundedSymmetricComparison hbdd r hr
  refine ⟨1, max 1 C, zero_lt_one, le_max_left _ _, ?_⟩
  intro n hn μ hμ
  let _ := hμ.1
  obtain ⟨hl, hu⟩ := h n hn μ hμ
  let j : Fin r := ⟨0, by omega⟩
  have hf : 0 ≤ FiberScale r n μ :=
    (integral_nonneg (fun t ↦ fiberMaximum_nonneg (fun k ↦ by have := hn k; omega) t j)).trans
      (integral_fiberMaximum_le_fiberScale μ j)
  exact ⟨by simpa using hl, hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hf)⟩

end NLA.Statements.TR21

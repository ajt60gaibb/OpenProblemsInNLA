import NLA.TR21.Tensor
import Mathlib.MeasureTheory.Integral.Pi

/-! The deterministic and expected lower bounds in the TR-21 comparison. -/

open scoped BigOperators
open Finset MeasureTheory

namespace NLA.Statements.TR21

variable {r : ℕ} {n : Fin r → ℕ}

/-- A choice of all tensor coordinates other than the coordinate in mode `j`. -/
abbrev FiberIndex (n : Fin r → ℕ) (j : Fin r) := (k : {k : Fin r // k ≠ j}) → Fin (n k)

def fiberEntry (j : Fin r) (b : FiberIndex n j) (a : Fin (n j)) : TensorIndex r n :=
  (Equiv.piSplitAt j fun k ↦ Fin (n k)).symm (a, b)

@[simp] theorem fiberEntry_same (j : Fin r) (b : FiberIndex n j) (a : Fin (n j)) :
    fiberEntry j b a j = a := by
  simp [fiberEntry, Equiv.piSplitAt_symm_apply]

@[simp] theorem fiberEntry_other (j : Fin r) (b : FiberIndex n j) (a : Fin (n j))
    (k : Fin r) (h : k ≠ j) : fiberEntry j b a k = b ⟨k, h⟩ := by
  simp [fiberEntry, Equiv.piSplitAt_symm_apply, h]

theorem fiberEntry_update (j : Fin r) (i : TensorIndex r n) (a : Fin (n j)) :
    fiberEntry j (fun k ↦ i k) a = Function.update i j a := by
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [h, Function.update_of_ne]

theorem sum_tensorIndex_eq_sum_fiber (j : Fin r) (f : TensorIndex r n → ℝ) :
    ∑ i, f i = ∑ b : FiberIndex n j, ∑ a : Fin (n j), f (fiberEntry j b a) := by
  classical
  rw [← (Equiv.piSplitAt j fun k ↦ Fin (n k)).symm.sum_comp f, Fintype.sum_prod_type,
    sum_comm]
  rfl

theorem fiberNorm_nonneg (t : Tensor r n) (j : Fin r) (i : TensorIndex r n) :
    0 ≤ FiberNorm t j i :=
  Real.sqrt_nonneg _

private theorem fiberMaximum_bddAbove (t : Tensor r n) (j : Fin r) :
    BddAbove {y : ℝ | ∃ i : TensorIndex r n, y = FiberNorm t j i} := by
  have h : {y : ℝ | ∃ i : TensorIndex r n, y = FiberNorm t j i} =
      Set.range (FiberNorm t j) := by
    ext y
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.symm⟩
  rw [h]
  exact (Set.finite_range _).bddAbove

theorem fiberNorm_le_fiberMaximum (t : Tensor r n) (j : Fin r) (i : TensorIndex r n) :
    FiberNorm t j i ≤ FiberMaximum t j :=
  le_csSup (fiberMaximum_bddAbove t j) ⟨i, rfl⟩

theorem fiberMaximum_le (hn : ∀ j, 0 < n j) {t : Tensor r n} {j : Fin r} {bound : ℝ}
    (h : ∀ i, FiberNorm t j i ≤ bound) : FiberMaximum t j ≤ bound := by
  unfold FiberMaximum
  let i : TensorIndex r n := fun k ↦ ⟨0, hn k⟩
  refine csSup_le ⟨FiberNorm t j i, i, rfl⟩ ?_
  rintro _ ⟨i, rfl⟩
  exact h i

theorem fiberMaximum_nonneg (hn : ∀ j, 0 < n j) (t : Tensor r n) (j : Fin r) :
    0 ≤ FiberMaximum t j :=
  (fiberNorm_nonneg t j (fun k ↦ ⟨0, hn k⟩)).trans (fiberNorm_le_fiberMaximum t j _)

private theorem contraction_fiber (t : Tensor r n) (j : Fin r) (i : TensorIndex r n)
    (v : Fin (n j) → ℝ) :
    Contraction t (Function.update (fun k ↦ coordinateVector (i k)) j v) =
      ∑ a, t (Function.update i j a) * v a := by
  classical
  let x := Function.update (fun k ↦ coordinateVector (i k)) j v
  unfold Contraction
  rw [sum_tensorIndex_eq_sum_fiber j]
  change (∑ b : FiberIndex n j, ∑ a : Fin (n j),
      t (fiberEntry j b a) * ∏ k, x k (fiberEntry j b a k)) = _
  rw [sum_eq_single (fun k : {k : Fin r // k ≠ j} ↦ i k)]
  · apply sum_congr rfl
    intro a _
    have hprod : (∏ k, x k (Function.update i j a k)) = v a := by
      rw [← prod_erase_mul _ _ (mem_univ j)]
      have hother : (∏ k ∈ univ.erase j, x k (Function.update i j a k)) = 1 := by
        apply prod_eq_one
        intro k hk
        have h := (mem_erase.mp hk).1
        simp [x, Function.update_of_ne h, coordinateVector]
      simp [hother, x]
    rw [fiberEntry_update, hprod]
  · intro b _ hb
    obtain ⟨k, hk⟩ : ∃ k : {k : Fin r // k ≠ j}, b k ≠ i k := by
      by_contra! h
      exact hb (funext h)
    apply sum_eq_zero
    intro a _
    have hz : x k (fiberEntry j b a k) = 0 := by
      simp [x, coordinateVector, k.property, hk]
    rw [prod_eq_zero (mem_univ (k : Fin r)) hz, mul_zero]
  · simp

/-- A fibre is the contraction against coordinate vectors in all other modes. -/
theorem fiberNorm_le_injectiveNorm (hn : ∀ j, 0 < n j) (t : Tensor r n)
    (j : Fin r) (i : TensorIndex r n) : FiberNorm t j i ≤ InjectiveNorm t := by
  classical
  let v := fun a : Fin (n j) ↦ t (Function.update i j a)
  let d := FiberNorm t j i
  have hd : 0 ≤ d := fiberNorm_nonneg t j i
  by_cases hz : d = 0
  · exact hz.le.trans (injectiveNorm_nonneg hn t)
  have hd2 : d ^ 2 = ∑ a, v a ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  let u := fun a : Fin (n j) ↦ v a / d
  let x := Function.update (fun k ↦ coordinateVector (i k)) j u
  have hx : UnitVectors x := by
    intro k
    by_cases h : k = j
    · subst k
      simp only [x, Function.update_self, u, div_pow, ← sum_div, ← hd2]
      exact div_self (pow_ne_zero _ hz)
    · simp [x, Function.update_of_ne h]
  have hval : Contraction t x = d := by
    rw [contraction_fiber]
    change (∑ a, v a * (v a / d)) = d
    simp only [← mul_div_assoc, ← pow_two, ← sum_div, ← hd2]
    rw [pow_two, mul_div_cancel_right₀ _ hz]
  simpa [hval, abs_of_nonneg hd] using abs_contraction_le_injectiveNorm t hx

theorem fiberMaximum_le_injectiveNorm (hn : ∀ j, 0 < n j) (t : Tensor r n)
    (j : Fin r) : FiberMaximum t j ≤ InjectiveNorm t :=
  fiberMaximum_le hn fun i ↦ fiberNorm_le_injectiveNorm hn t j i

theorem continuous_fiberNorm (j : Fin r) (i : TensorIndex r n) :
    Continuous fun t : Tensor r n ↦ FiberNorm t j i := by
  unfold FiberNorm
  fun_prop

theorem continuous_fiberMaximum (j : Fin r) :
    Continuous fun t : Tensor r n ↦ FiberMaximum t j := by
  let f : Tensor r n → TensorIndex r n → ℝ := fun t i ↦ FiberNorm t j i
  have hf : Continuous (Function.uncurry f) := by
    refine continuous_prod_of_discrete_right.mpr ?_
    exact fun i ↦ continuous_fiberNorm j i
  convert (Set.finite_univ (α := TensorIndex r n)).isCompact.continuous_sSup (f := f) hf using 1
  funext t
  unfold FiberMaximum
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, f, eq_comm]

theorem integrable_injectiveNorm (hn : ∀ j, 0 < n j) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    Integrable (InjectiveNorm (r := r) (n := n)) (TensorLaw r n μ) := by
  have hi (i : TensorIndex r n) : Integrable (fun t : Tensor r n ↦ |t i|) (TensorLaw r n μ) := by
    simpa [Real.norm_eq_abs, TensorLaw] using
      (integrable_comp_eval (i := i) (μ := fun _ : TensorIndex r n ↦ μ) hμ).norm
  apply (integrable_finsetSum _ fun i _ ↦ hi i).mono' continuous_injectiveNorm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (injectiveNorm_nonneg hn t)]
    exact injectiveNorm_le_sum_abs hn t

theorem integrable_fiberMaximum (hn : ∀ j, 0 < n j) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℝ ↦ z) μ) (j : Fin r) :
    Integrable (fun t : Tensor r n ↦ FiberMaximum t j) (TensorLaw r n μ) := by
  apply (integrable_injectiveNorm hn hμ).mono' (continuous_fiberMaximum j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (fiberMaximum_nonneg hn t j)]
    exact fiberMaximum_le_injectiveNorm hn t j

theorem iSup_fiberMaximum_nonneg (hr : 0 < r) (hn : ∀ j, 0 < n j) (t : Tensor r n) :
    0 ≤ ⨆ j, FiberMaximum t j :=
  le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hr⟩ (fiberMaximum_nonneg hn t _)

theorem integrable_iSup_fiberMaximum (hr : 0 < r) (hn : ∀ j, 0 < n j) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    Integrable (fun t : Tensor r n ↦ ⨆ j, FiberMaximum t j) (TensorLaw r n μ) := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hmeas := Measurable.iSup (fun j ↦ (continuous_fiberMaximum (n := n) j).measurable)
  refine (integrable_injectiveNorm hn hμ).mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (iSup_fiberMaximum_nonneg hr hn t)]
  exact ciSup_le fun j ↦ fiberMaximum_le_injectiveNorm hn t j

/-- The coefficient-one lower comparison requires a finite first moment only. -/
theorem fiberScale_le_expectedInjectiveNorm (hr : 0 < r) (hn : ∀ j, 0 < n j)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    FiberScale r n μ ≤ ExpectedInjectiveNorm r n μ := by
  unfold FiberScale
  refine csSup_le ⟨_, ⟨0, hr⟩, rfl⟩ ?_
  rintro _ ⟨j, rfl⟩
  exact integral_mono (integrable_fiberMaximum hn hμ j) (integrable_injectiveNorm hn hμ)
    fun t ↦ fiberMaximum_le_injectiveNorm hn t j

end NLA.Statements.TR21

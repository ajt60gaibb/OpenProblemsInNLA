import NLA.TR21.Fiber
import Mathlib.Probability.Moments.Variance

/-! The root mean square of a bounded fibre is controlled by its mean norm. -/

open scoped BigOperators ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory

namespace NLA.Statements.TR21

theorem sqrt_mean_le_mean_sqrt_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ}
    (hS : MemLp S 2 P) (hS0 : ∀ t, 0 ≤ S t) (hroot : Integrable (fun t ↦ Real.sqrt (S t)) P)
    {b : ℝ} (hb : 0 ≤ b)
    (hvar : (∫ t, (S t - ∫ u, S u ∂P) ^ 2 ∂P) ≤ b ^ 2 * (∫ u, S u ∂P)) :
    Real.sqrt (∫ t, S t ∂P) ≤ (∫ t, Real.sqrt (S t) ∂P) + b := by
  let m := ∫ t, S t ∂P
  let d := Real.sqrt m
  have hm : 0 ≤ m := integral_nonneg hS0
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = m := Real.sq_sqrt hm
  change d ≤ _
  by_cases hm0 : m = 0
  · simp [d, hm0, add_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) hb]
  have hdpos : 0 < d := Real.sqrt_pos.mpr (lt_of_le_of_ne hm (Ne.symm hm0))
  -- Cauchy–Schwarz against 1, in the form (E|S - m|)² ≤ E[(S - m)²].
  have hdev : MemLp (fun t ↦ |S t - m|) 2 P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hS.sub (memLp_const m)).norm
  have hcs := variance_nonneg (fun t ↦ |S t - m|) P
  rw [variance_eq_sub hdev] at hcs
  simp only [Pi.pow_apply, sq_abs, sub_nonneg] at hcs
  have hdiff : (∫ t, |S t - m| ∂P) ≤ Real.sqrt (∫ t, (S t - m) ^ 2 ∂P) :=
    (Real.le_sqrt (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).mpr hcs
  have hp (t : Ω) : d - Real.sqrt (S t) ≤ |S t - m| / d := by
    have hden : 0 < Real.sqrt (S t) + d := by positivity
    calc
      _ ≤ |S t - m| / (Real.sqrt (S t) + d) := by
        rw [le_div_iff₀ hden]
        nlinarith [Real.sq_sqrt (hS0 t), neg_le_abs (S t - m)]
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hdpos
        (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have h := integral_mono ((integrable_const d).sub hroot)
    ((hdev.integrable (by norm_num)).div_const d) hp
  change (∫ t, d - Real.sqrt (S t) ∂P) ≤ ∫ t, |S t - m| / d ∂P at h
  rw [integral_sub (integrable_const _) hroot, integral_const, probReal_univ, one_smul,
    integral_div] at h
  have hbd : Real.sqrt (∫ t, (S t - m) ^ 2 ∂P) ≤ b * d := by
    refine (Real.sqrt_le_sqrt hvar).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb]
  have hfinal := h.trans ((div_le_iff₀ hdpos).mpr (hdiff.trans hbd))
  linarith

/-- For bounded entries, the root of the summed second moments of any
fibre is at most its expected Euclidean norm plus the entry cutoff. -/
theorem sqrt_varianceScale_le_fiberScale {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ j, 0 < n j) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ᵐ z ∂μ, |z| ≤ b) (j : Fin r) :
    Real.sqrt ((n j : ℝ) * ∫ z, z ^ 2 ∂μ) ≤
      (∫ t : Tensor r n, FiberMaximum t j ∂TensorLaw r n μ) + b := by
  classical
  let i : TensorIndex r n := fun k ↦ ⟨0, hn k⟩
  let P := TensorLaw r n μ
  have : IsProbabilityMeasure P := by unfold P TensorLaw; infer_instance
  let σ2 := ∫ z : ℝ, z ^ 2 ∂μ
  let X (a : Fin (n j)) (t : Tensor r n) := (t (Function.update i j a)) ^ 2
  let S (t : Tensor r n) := ∑ a, X a t
  have hval : MemLp (fun z : ℝ ↦ z) 2 μ :=
    MemLp.of_bound aestronglyMeasurable_id b (by simpa only [Real.norm_eq_abs] using hbound)
  have hvalInt : Integrable (fun z : ℝ ↦ z) μ := hval.integrable (by norm_num)
  have hq : MemLp (fun z : ℝ ↦ z ^ 2) 2 μ := by
    apply MemLp.of_bound (by fun_prop) (b ^ 2)
    filter_upwards [hbound] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z), sq_abs] using
      pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hX (a : Fin (n j)) : MemLp (X a) 2 P :=
    hq.comp_measurePreserving (measurePreserving_eval (fun _ : TensorIndex r n ↦ μ) _)
  have hXi (a : Fin (n j)) : Integrable (X a) P := (hX a).integrable (by norm_num)
  have hS : MemLp S 2 P := by
    change MemLp (fun t ↦ ∑ a, X a t) 2 P
    rw [show (fun t ↦ ∑ a, X a t) = ∑ a, X a by funext t; simp [Finset.sum_apply]]
    exact memLp_finsetSum' univ (fun a _ ↦ hX a)
  have hmean : (∫ t, S t ∂P) = (n j : ℝ) * σ2 := by
    unfold S
    rw [integral_finsetSum _ fun a _ ↦ hXi a]
    simp_rw [show ∀ a, (∫ t, X a t ∂P) = σ2 from fun a ↦
      integral_comp_eval (i := Function.update i j a) (μ := fun _ : TensorIndex r n ↦ μ)
        hq.aestronglyMeasurable, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hInd : iIndepFun X P := by
    have hinj : Function.Injective (Function.update i j) := by
      intro a a' h
      simpa using congrFun h j
    exact (iIndepFun_pi (μ := fun _ : TensorIndex r n ↦ μ)
      (X := fun _ (z : ℝ) ↦ z ^ 2) (fun _ ↦ hq.aestronglyMeasurable.aemeasurable)).precomp hinj
  have hvariance : Var[S; P] ≤ b ^ 2 * ((n j : ℝ) * σ2) := by
    change variance (fun t ↦ ∑ a, X a t) P ≤ _
    rw [show (fun t ↦ ∑ a, X a t) = ∑ a, X a by funext t; simp [Finset.sum_apply]]
    rw [IndepFun.variance_sum (fun a _ ↦ hX a) (fun a _ c _ h ↦ hInd.indepFun h)]
    have happ (a : Fin (n j)) : Var[X a; P] ≤ b ^ 2 * σ2 := by
      calc
        _ ≤ ∫ t, (X a t) ^ 2 ∂P := variance_le_expectation_sq (hX a).aestronglyMeasurable
        _ = ∫ z : ℝ, (z ^ 2) ^ 2 ∂μ :=
          integral_comp_eval (i := Function.update i j a) (μ := fun _ : TensorIndex r n ↦ μ)
            (f := fun z : ℝ ↦ (z ^ 2) ^ 2) (by fun_prop)
        _ ≤ _ := by
          rw [← integral_const_mul]
          apply integral_mono_ae hq.integrable_sq ((hq.integrable (by norm_num)).const_mul _)
          filter_upwards [hbound] with z hz
          have hsq : z ^ 2 ≤ b ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg z) |>.trans_eq' (pow_two (z ^ 2)).symm
    exact (sum_le_sum fun a _ ↦ happ a).trans_eq (by simp [nsmul_eq_mul]; ring)
  have hroot : Integrable (fun t ↦ Real.sqrt (S t)) P := by
    apply (integrable_fiberMaximum hn hvalInt j).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun t ↦ by
      change ‖FiberNorm t j i‖ ≤ FiberMaximum t j
      rw [Real.norm_eq_abs, abs_of_nonneg (fiberNorm_nonneg t j i)]
      exact fiberNorm_le_fiberMaximum t j i
  have hvariance' : (∫ t, (S t - ∫ u, S u ∂P) ^ 2 ∂P) ≤ b ^ 2 * (∫ u, S u ∂P) := by
    rw [← variance_eq_integral hS.aemeasurable, hmean]
    exact hvariance
  have hroot' := sqrt_mean_le_mean_sqrt_add hS
    (fun t ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hroot hb hvariance'
  rw [hmean] at hroot'
  exact hroot'.trans (add_le_add_left
    (integral_mono hroot (integrable_fiberMaximum hn hvalInt j) (fun t ↦ fiberNorm_le_fiberMaximum t j i)) b)

end NLA.Statements.TR21

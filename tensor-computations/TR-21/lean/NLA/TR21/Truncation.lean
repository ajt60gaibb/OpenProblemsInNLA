import NLA.TR21.GroupTail
import NLA.TR21.Fiber

/-! Control of the entries above twice the expected maximum entry. -/

open scoped BigOperators
open Finset MeasureTheory

namespace NLA.Statements.TR21

noncomputable def tailAt (b z : ℝ) : ℝ := z - clipAt b z

theorem measurable_tailAt (b : ℝ) : Measurable (tailAt b) :=
  measurable_id.sub (measurable_clipAt b)

theorem abs_tailAt_le (b z : ℝ) : |tailAt b z| ≤ |z| := by
  by_cases h : |z| ≤ b <;> simp [tailAt, clipAt, h]

private noncomputable def belowCutoff (b z : ℝ) : ℝ := if |z| ≤ b then 1 else 0

private theorem belowCutoff_mem_Icc (b z : ℝ) : belowCutoff b z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold belowCutoff
  split <;> simp

private theorem integrable_belowCutoff (b : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (belowCutoff b) μ := by
  apply Integrable.of_mem_Icc 0 1 _ (Filter.Eventually.of_forall (belowCutoff_mem_Icc b))
  exact (measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const).aemeasurable

theorem integrable_tensor_supNorm {ι : Type*} [Fintype ι] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    Integrable (fun t : ι → ℝ ↦ ‖t‖) (Measure.pi (fun _ : ι ↦ μ)) := by
  have h (i : ι) := (integrable_comp_eval (i := i) (μ := fun _ : ι ↦ μ) hμ).norm
  refine (integrable_finsetSum univ fun i _ ↦ h i).mono' continuous_norm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t ↦ by
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg t)]
    exact (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr
      (fun i ↦ by simpa only [Real.norm_eq_abs] using
        single_le_sum (fun j _ ↦ abs_nonneg (t j)) (mem_univ i))

/-- The expected total absolute mass above twice the expected maximum is
at most twice the expected maximum. -/
theorem integral_sum_abs_tailAt_le {ι : Type*} [Fintype ι] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℝ ↦ z) μ) :
    let P := Measure.pi (fun _ : ι ↦ μ)
    let M := ∫ t : ι → ℝ, ‖t‖ ∂P
    (∫ t : ι → ℝ, ∑ i, |tailAt (2 * M) (t i)| ∂P) ≤ 2 * M := by
  classical
  dsimp only
  let P := Measure.pi (fun _ : ι ↦ μ)
  let M := ∫ t : ι → ℝ, ‖t‖ ∂P
  let b := 2 * M
  let g := belowCutoff b
  let U := fun z : ℝ ↦ |tailAt b z|
  have hnorm := integrable_tensor_supNorm (ι := ι) hμ
  have hU : Integrable U μ :=
    hμ.abs.mono' (continuous_abs.measurable.comp (measurable_tailAt b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        simpa only [U, Real.norm_eq_abs, abs_abs] using abs_tailAt_le b z)
  have hUg (i : ι) : Integrable (fun t : ι → ℝ ↦ U (t i)) P :=
    integrable_comp_eval hU
  change (∫ t : ι → ℝ, ∑ i, U (t i) ∂P) ≤ b
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  by_cases hb : b = 0
  · have hMe : M = 0 := by dsimp [b] at hb; linarith
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun t : ι → ℝ ↦
      norm_nonneg t) hnorm).mp hMe
    rw [hb]
    apply le_of_eq
    rw [← integral_zero (μ := P) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [h0] with t ht
    have ht0 : t = 0 := norm_eq_zero.mp ht
    simp [ht0, U, tailAt, clipAt]
  have hb0 : 0 < b := lt_of_le_of_ne (by dsimp [b]; positivity) (Ne.symm hb)
  let G : Set (ι → ℝ) := {t | ‖t‖ ≤ b}
  have hG : MeasurableSet G := measurableSet_le (by fun_prop) measurable_const
  have hprob : (1 / 2 : ℝ) ≤ P.real G := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun t : ι → ℝ ↦ norm_nonneg t) hnorm b
    have hmono : P.real Gᶜ ≤ P.real {t : ι → ℝ | b ≤ ‖t‖} :=
      measureReal_mono fun t ht ↦ (lt_of_not_ge (show ¬ ‖t‖ ≤ b from ht)).le
    have hM' : M / b = 1 / 2 := by
      have hM0 : M ≠ 0 := fun hz ↦ hb (by simp [b, hz])
      dsimp [b]
      field_simp
    have hhalf : P.real {t : ι → ℝ | b ≤ ‖t‖} ≤ 1 / 2 := by
      rw [← hM', le_div_iff₀ hb0, mul_comm]
      exact hm
    have hcomp : P.real Gᶜ = 1 - P.real G := probReal_compl_eq_one_sub hG
    linarith [hmono.trans hhalf]
  let marker (i : ι) (t : ι → ℝ) := ∏ j ∈ univ.erase i, g (t j)
  have hmarker (i : ι) (t : ι → ℝ) : marker i t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨prod_nonneg fun j _ ↦ (belowCutoff_mem_Icc b (t j)).1,
      prod_le_one (fun j _ ↦ (belowCutoff_mem_Icc b (t j)).1)
        (fun j _ ↦ (belowCutoff_mem_Icc b (t j)).2)⟩
  have hmarkerG (i : ι) (t : ι → ℝ) (ht : t ∈ G) : marker i t = 1 := by
    apply prod_eq_one
    intro j _
    have h : |t j| ≤ b := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm t j).trans ht
    simp [g, belowCutoff, h]
  let q := ∫ z, g z ∂μ
  have hfactor (i : ι) (f : ℝ → ℝ) :
      (∫ t : ι → ℝ, f (t i) * marker i t ∂P) =
        (∫ z, f z ∂μ) * ∏ j ∈ univ.erase i, q := by
    let F (j : ι) := if j = i then f else g
    have heq (t : ι → ℝ) : (∏ j, F j (t j)) = f (t i) * marker i t := by
      rw [← prod_erase_mul _ _ (mem_univ i), mul_comm]
      simp only [F, if_pos rfl, marker]
      congr 1
      exact prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]
    have heq' : (∏ j, ∫ z, F j z ∂μ) = (∫ z, f z ∂μ) * ∏ j ∈ univ.erase i, q := by
      rw [← prod_erase_mul _ _ (mem_univ i), mul_comm]
      simp only [F, if_pos rfl]
      congr 1
      exact prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj, q]
    simpa only [heq, heq'] using integral_fintype_prod_eq_prod (E := fun _ : ι ↦ ℝ) (μ := fun _ : ι ↦ μ) F
  have hint (i : ι) (f : ℝ → ℝ) (hf : Integrable f μ) :
      Integrable (fun t : ι → ℝ ↦ f (t i) * marker i t) P := by
    let F (j : ι) := if j = i then f else g
    have hF (j : ι) : Integrable (F j) μ := by
      by_cases hj : j = i <;> simp [F, hj, hf, g, integrable_belowCutoff]
    convert Integrable.fintype_prod (μ := fun _ : ι ↦ μ) hF using 1
    funext t
    rw [← prod_erase_mul _ _ (mem_univ i), mul_comm]
    simp only [F, if_pos rfl, marker]
    congr 1
    exact prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]
  have hq (i : ι) : (1 / 2 : ℝ) ≤ ∏ j ∈ univ.erase i, q := by
    have hm : Integrable (marker i) P := by simpa using hint i (fun _ ↦ 1) (integrable_const _)
    have hmono : G.indicator (fun _ ↦ (1 : ℝ)) ≤ marker i := by
      intro t
      by_cases ht : t ∈ G
      · simp [ht, hmarkerG i t ht]
      · simpa [ht] using (hmarker i t).1
    have hh := integral_mono ((integrable_const (1 : ℝ)).indicator hG) hm hmono
    change (∫ t, G.indicator (1 : (ι → ℝ) → ℝ) t ∂P) ≤ _ at hh
    rw [integral_indicator_one hG, ← show
      (∫ t : ι → ℝ, (fun _ : ℝ ↦ 1) (t i) * marker i t ∂P) =
      (∫ t : ι → ℝ, marker i t ∂P) by simp,
      hfactor i (fun _ ↦ 1)] at hh
    simpa using hprob.trans hh
  have hpoint (t : ι → ℝ) : ∑ i, U (t i) * marker i t ≤ ‖t‖ := by
    by_cases ht : ∃ i, b < |t i|
    · obtain ⟨i, hi⟩ := ht
      rw [sum_eq_single i]
      · exact (mul_le_of_le_one_right (abs_nonneg _) (hmarker i t).2).trans
          ((abs_tailAt_le b (t i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm t i))
      · intro j _ hj
        have hzero : g (t i) = 0 := by simp [g, belowCutoff, not_le.mpr hi]
        have hmark : marker j t = 0 := prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, mem_univ i⟩) hzero
        rw [hmark, mul_zero]
      · simp
    · rw [sum_eq_zero]
      · exact norm_nonneg _
      · intro i _
        have hi : |t i| ≤ b := le_of_not_gt fun h ↦ ht ⟨i, h⟩
        simp [U, tailAt, clipAt, hi]
  have hadd := integral_mono (integrable_finsetSum univ fun i _ ↦ hint i U hU) hnorm hpoint
  rw [integral_finsetSum univ fun i _ ↦ hint i U hU] at hadd
  simp_rw [hfactor] at hadd
  have hgoal : (1 / 2 : ℝ) * (∫ t : ι → ℝ, ∑ i, U (t i) ∂P) ≤ M := by
    rw [integral_finsetSum univ fun i _ ↦ hUg i, mul_sum]
    refine (sum_le_sum fun i _ ↦ ?_).trans hadd
    rw [integral_comp_eval (i := i) hU.aestronglyMeasurable, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hq i) (integral_nonneg fun _ ↦ abs_nonneg _)
  dsimp [b]
  linarith

end NLA.Statements.TR21

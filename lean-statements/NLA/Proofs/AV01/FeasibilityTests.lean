import NLA.Proofs.AV01.Characterization
import Mathlib.Topology.MetricSpace.Bounded

/-! Colbrook's exact recession and zero-slack feasibility tests.
Their bit-time implementation is outside these geometric statements. -/

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.Proofs.AV01

open NLA.Computation.BinaryEncoding
open NLA.Statements.AV01
open Matrix Set

private def upperSide (a : AVInput) (x : Fin a.n → ℝ) (i : Fin a.n) : ℝ :=
  (realMatrix a).mulVec x i + |x i|

theorem mem_feasibleRegion_iff_paired_inequalities {a : AVInput} {x : Fin a.n → ℝ} :
    x ∈ feasibleRegion a ↔ ∀ i,
      (realMatrix a).mulVec x i + x i ≤ realRhs a i ∧
      (realMatrix a).mulVec x i - x i ≤ realRhs a i := by
  change (∀ i, |x i| ≤ realRhs a i - (realMatrix a).mulVec x i) ↔ _
  simp only [abs_le]
  constructor <;> intro h i <;> obtain ⟨h₁, h₂⟩ := h i <;> exact ⟨by linarith, by linarith⟩

private theorem mem_feasibleRegion_iff {a : AVInput} {x : Fin a.n → ℝ} :
    x ∈ feasibleRegion a ↔ ∀ i, upperSide a x i ≤ realRhs a i := by
  change (∀ i, |x i| ≤ realRhs a i - (realMatrix a).mulVec x i) ↔ _
  constructor <;> intro h i <;> have hi := h i <;> dsimp [upperSide] at * <;> linarith

def RecessionDirection (a : AVInput) (x : Fin a.n → ℝ) : Prop :=
  ∀ i, upperSide a x i ≤ 0

/-- The exact rational-coefficient linear recession feasibility system. -/
def RecessionFeasible (a : AVInput) : Prop :=
  ∃ x : Fin a.n → ℝ, (∀ i,
    (realMatrix a).mulVec x i + x i ≤ 0 ∧ (realMatrix a).mulVec x i - x i ≤ 0) ∧
    -(∑ i, (realMatrix a).mulVec x i) = 1

/-- The test for a feasible point with zero slack in row i. -/
def ZeroSlackFeasible (a : AVInput) (i : Fin a.n) : Prop :=
  ∃ x : Fin a.n → ℝ, (∀ j,
    (realMatrix a).mulVec x j + x j ≤ realRhs a j ∧
    (realMatrix a).mulVec x j - x j ≤ realRhs a j) ∧
    (realMatrix a).mulVec x i = realRhs a i

private theorem recessionDirection_iff_paired {a : AVInput} {x : Fin a.n → ℝ} :
    RecessionDirection a x ↔ ∀ i,
      (realMatrix a).mulVec x i + x i ≤ 0 ∧ (realMatrix a).mulVec x i - x i ≤ 0 := by
  constructor
  · intro h i
    have hi := h i
    dsimp [upperSide] at hi
    exact ⟨by linarith [le_abs_self (x i)], by linarith [neg_le_abs (x i)]⟩
  · intro h i
    obtain ⟨h₁, h₂⟩ := h i
    dsimp [upperSide]
    rw [abs_eq_max_neg]
    rw [add_max]
    exact max_le h₁ (by linarith)

private theorem upperSide_smul (a : AVInput) (x : Fin a.n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin a.n) : upperSide a (t • x) i = t * upperSide a x i := by
  simp only [upperSide, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
  ring

private theorem recessionDirection_smul {a : AVInput} {x : Fin a.n → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hx : RecessionDirection a x) : RecessionDirection a (t • x) := by
  intro i
  rw [upperSide_smul a x ht i]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hx i)

theorem recessionFeasible_iff {a : AVInput} :
    RecessionFeasible a ↔ ∃ x : Fin a.n → ℝ, x ≠ 0 ∧ RecessionDirection a x := by
  constructor
  · rintro ⟨x, hx, hn⟩
    refine ⟨x, ?_, recessionDirection_iff_paired.mpr hx⟩
    intro he
    subst x
    norm_num at hn
  · rintro ⟨x, hx, hr⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    have hnonneg (j : Fin a.n) : |x j| ≤ -(realMatrix a).mulVec x j := by
      have h := hr j
      dsimp [upperSide] at h
      linarith
    let c := -(∑ j, (realMatrix a).mulVec x j)
    have hp : 0 < c := by
      change 0 < -(∑ j, (realMatrix a).mulVec x j)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_pos' (fun j _ => (abs_nonneg _).trans (hnonneg j))
        ⟨i, Finset.mem_univ i, (abs_pos.mpr hi).trans_le (hnonneg i)⟩
    refine ⟨c⁻¹ • x, recessionDirection_iff_paired.mp
      (recessionDirection_smul (inv_nonneg.mpr hp.le) hr), ?_⟩
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change -(c⁻¹ * ∑ j, (realMatrix a).mulVec x j) = 1
    have hc : c⁻¹ * c = 1 := inv_mul_cancel₀ hp.ne'
    rw [← hc]
    dsimp [c]
    ring

private theorem continuous_upperSide (a : AVInput) (i : Fin a.n) :
    Continuous (fun x => upperSide a x i) := by
  simp only [upperSide, Matrix.mulVec, dotProduct]
  fun_prop

theorem isClosed_feasibleRegion (a : AVInput) : IsClosed (feasibleRegion a) := by
  have he : feasibleRegion a = ⋂ i, {x | upperSide a x i ≤ realRhs a i} := by
    ext x
    simp [mem_feasibleRegion_iff]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (continuous_upperSide a i) continuous_const

private noncomputable def positiveResidualSum (a : AVInput) (x : Fin a.n → ℝ) : ℝ :=
  ∑ i, max 0 (upperSide a x i)

private theorem continuous_positiveResidualSum (a : AVInput) : Continuous (positiveResidualSum a) := by
  unfold positiveResidualSum
  simp only [upperSide, Matrix.mulVec, dotProduct]
  fun_prop

private theorem positiveResidualSum_smul (a : AVInput) (x : Fin a.n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    positiveResidualSum a (t • x) = t * positiveResidualSum a x := by
  simp only [positiveResidualSum, upperSide_smul a x ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ ht, mul_zero]

private theorem isCompact_of_no_recession {a : AVInput} (hb : ∀ i, 0 ≤ realRhs a i)
    (h : ¬ RecessionFeasible a) : IsCompact (feasibleRegion a) := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleRegion a)
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin a.n → ℝ)]
  have hnorm (x : Fin a.n → ℝ) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases hnonzero : ∃ x : Fin a.n → ℝ, x ≠ 0
  · let C := Metric.sphere (0 : Fin a.n → ℝ) 1
    have hC : C.Nonempty := by
      obtain ⟨x, hx⟩ := hnonzero
      exact ⟨‖x‖⁻¹ • x, by simp [C, hnorm x hx]⟩
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : Fin a.n → ℝ) 1).exists_isMinOn
      hC (continuous_positiveResidualSum a).continuousOn
    have hz0 : z ≠ 0 := by
      intro he
      subst z
      norm_num [C, Metric.mem_sphere] at hz
    have hpos : 0 < positiveResidualSum a z := by
      have hnr : ¬ RecessionDirection a z := fun hr =>
        h (recessionFeasible_iff.mpr ⟨z, hz0, hr⟩)
      obtain ⟨i, hi⟩ : ∃ i, 0 < upperSide a z i := by
        by_contra! hn
        exact hnr hn
      exact Finset.sum_pos' (fun j _ => le_max_left _ _) ⟨i, Finset.mem_univ i, hi.trans_le (le_max_right _ _)⟩
    refine ⟨(∑ i, realRhs a i) / positiveResidualSum a z, fun x hx => ?_⟩
    have hB : 0 ≤ ∑ i, realRhs a i := Finset.sum_nonneg fun i _ => hb i
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hr : x = 0
    · simpa [hr] using div_nonneg hB hpos.le
    have hz' : ‖x‖⁻¹ • x ∈ C := by simp [C, hnorm x hr]
    have hr₀ : 0 < ‖x‖ := norm_pos_iff.mpr hr
    have hl : positiveResidualSum a (‖x‖⁻¹ • x) ≤ ∑ i, realRhs a i * ‖x‖⁻¹ := by
      rw [positiveResidualSum_smul a x (inv_nonneg.mpr hr₀.le), positiveResidualSum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm (realRhs a i)]
      exact mul_le_mul_of_nonneg_left (max_le (hb i) (mem_feasibleRegion_iff.mp hx i))
        (inv_nonneg.mpr hr₀.le)
    have hm := (hmin hz').trans hl
    rw [← Finset.sum_mul, ← div_eq_mul_inv] at hm
    have hfinal := (le_div_iff₀ hr₀).mp hm
    apply (le_div_iff₀ hpos).mpr
    rwa [mul_comm]
  · refine ⟨0, fun x _ => ?_⟩
    have hx : x = 0 := by by_contra hn; exact hnonzero ⟨x, hn⟩
    simp [hx]

private theorem no_recession_of_isCompact {a : AVInput} (hb : ∀ i, 0 ≤ realRhs a i)
    (hc : IsCompact (feasibleRegion a)) : ¬ RecessionFeasible a := by
  intro h
  obtain ⟨x, hx, hr⟩ := recessionFeasible_iff.mp h
  obtain ⟨r, hball⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin a.n → ℝ)).mp hc.isBounded
  let t := (max r 0 + 1) / ‖x‖
  have ht : 0 < t := div_pos (by linarith [le_max_right r 0]) (norm_pos_iff.mpr hx)
  have hy : t • x ∈ feasibleRegion a := mem_feasibleRegion_iff.mpr
    (fun i => (recessionDirection_smul ht.le hr i).trans (hb i))
  have hcontra := hball hy
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hcontra
  have hcancel : t * ‖x‖ = max r 0 + 1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
  rw [hcancel] at hcontra
  linarith [le_max_left r 0]

/-- The exact AV-01 solution count is equivalent to the (n+1) linear
feasibility rejections after the positive-right-hand-side check. -/
theorem feasibility_tests_characterization {a : AVInput} :
    HasExactSolutionCount a ↔
      (∀ i, 0 < realRhs a i) ∧ ¬ RecessionFeasible a ∧ (∀ i, ¬ ZeroSlackFeasible a i) := by
  rw [feasible_characterization]
  constructor
  · rintro ⟨hb, hc, hs⟩
    refine ⟨hb, no_recession_of_isCompact (fun i => (hb i).le) hc, ?_⟩
    rintro i ⟨x, hx, he⟩
    have h := hs x (mem_feasibleRegion_iff_paired_inequalities.mpr hx) i
    change 0 < realRhs a i - (realMatrix a).mulVec x i at h
    rw [he, sub_self] at h
    exact (lt_irrefl _ h)
  · rintro ⟨hb, hr, hf⟩
    refine ⟨hb, isCompact_of_no_recession (fun i => (hb i).le) hr, ?_⟩
    intro x hx i
    have hnonneg := (abs_nonneg (x i)).trans (hx i)
    apply lt_of_le_of_ne hnonneg
    intro hs
    apply hf i
    refine ⟨x, mem_feasibleRegion_iff_paired_inequalities.mp hx, ?_⟩
    change 0 = realRhs a i - (realMatrix a).mulVec x i at hs
    linarith

#assert_trust kernel feasibility_tests_characterization
#print axioms feasibility_tests_characterization

end NLA.Proofs.AV01

import Lee.Rational
import Lee.Endpoint
import Lee.Limit
import Lee.Series
import Mathlib.Topology.UniformSpace.Dini

/-!
# An unconditional series for the least simultaneous Schatten inequality constant

The first k+1 levels of rational matrices have fixed positive weights. Doubling
the moment order at each step makes the roots increase to the sharp constant.
The proof of uniformity in the exponent uses compactness. No numerical rate
of convergence over untested orders follows from that compactness argument.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee
open Set Filter Topology NLA.MI20

variable {m : ℕ} {p : ℝ}

theorem approx_le (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) (k : ℕ) :
    approx m p k ≤ sharp m p :=
  moment_le (samples m) (score p) (score_nonneg m p) (sharp_nonneg_Icc hm hp hp')
    (fun x => ratio_le_sharp_Icc hm hp hp' x.2) k

/-- Only the finite power-mean loss on already sampled points is estimated here. -/
theorem finite_test_error (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2)
    {i k : ℕ} (hik : i ≤ k) {x : Sample m} (hx : x ∈ samples m i) :
    score p x - approx m p k ≤ sharp m p *
      (((i:ℝ)+1) * Real.log 2 + Real.log ((samples m i).card : ℝ)) / 2^k :=
  moment_grid_error (samples m) (score p) (score_nonneg m p)
    (fun y => ratio_le_sharp_Icc hm hp hp' y.2) hik hx

/-- Pointwise convergence. The target includes matrices of every finite order. -/
theorem approx_tendsto (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    Tendsto (approx m p) atTop (𝓝 (sharp m p)) := by
  refine moment_tendsto (samples m) (score p) (score_nonneg m p) (sharp_nonneg_Icc hm hp hp')
    (fun x => ratio_le_sharp_Icc hm hp hp' x.2) ?_
  intro c hc
  exact sharp_le_of_samples (zero_lt_one.trans_le hp) (b := sharp m p)
    (fun A => sharp_bound_Icc hm hp hp' A) hc

/-- The convergence is uniform on the entire closed interval for each fixed m. -/
theorem approx_uniform (hm : 1 ≤ m) :
    TendstoUniformlyOn (fun k p => approx m p k) (sharp m) atTop (Icc 1 2) := by
  refine Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc ?_
    (fun p _ => approx_mono m p) (continuousOn_sharp_Icc hm)
    (fun _ hp => approx_tendsto hm hp.1 hp.2)
  intro k
  exact continuousOn_moment (samples m) (fun p => score p)
    (fun x => continuousOn_ratio_Icc x.2) k

/-- Each increment is a difference of two explicitly specified finite sums with roots. -/
def increment (m : ℕ) (p : ℝ) (j : ℕ) : ℝ := approx m p (j+1) - approx m p j

def seriesValue (m : ℕ) (p : ℝ) : ℝ := approx m p 0 + ∑' j, increment m p j

theorem increment_nonneg (m : ℕ) (p : ℝ) (j : ℕ) : 0 ≤ increment m p j :=
  sub_nonneg.mpr (approx_mono m p (Nat.le_succ j))

theorem hasSum_increment (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    HasSum (increment m p) (sharp m p - approx m p 0) :=
  sums_of_mono (approx_mono m p) (approx_tendsto hm hp hp')

theorem absolute_convergence (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    Summable (fun j => |increment m p j|) := by
  simpa only [abs_of_nonneg (increment_nonneg m p _)] using
    (hasSum_increment hm hp hp').summable

theorem series_eq_sharp (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    seriesValue m p = sharp m p := by
  unfold seriesValue
  rw [(hasSum_increment hm hp hp').tsum_eq, add_sub_cancel]

theorem partial_sum_eq (m : ℕ) (p : ℝ) (k : ℕ) :
    approx m p 0 + ∑ j ∈ Finset.range k, increment m p j = approx m p k := by
  simp only [increment, Finset.sum_range_sub, add_sub_cancel]

/-- The series is characterized by the original inequalities, without using
the definition of the supremum in the statement. -/
theorem series_isLeast (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    IsLeast {c : ℝ | 0 ≤ c ∧
      ∀ {n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
        schattenNorm p (∑ i, A i) ≤ c * schattenNorm p (∑ i, matrixAbs (A i))}
      (seriesValue m p) := by
  rw [series_eq_sharp hm hp hp']
  exact sharp_isLeast_Icc hm hp hp'

/-- Every smaller nonnegative proposal is refuted already on a finite rational grid. -/
theorem smaller_fails (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2)
    {c : ℝ} (hc : 0 ≤ c) (hlt : c < seriesValue m p) :
    ∃ (k n : ℕ) (A : Tuple m n), n ≤ k ∧ A ∈ grid k m n ∧
      c * den p A < num p A := by
  rw [series_eq_sharp hm hp hp'] at hlt
  by_contra! h
  apply hlt.not_ge
  apply sharp_le_of_samples (zero_lt_one.trans_le hp) (b := sharp m p)
    (fun A => sharp_bound_Icc hm hp hp' A)
  rintro k ⟨n,A⟩ hx
  obtain ⟨hn,ha⟩ := Finset.mem_sigma.mp hx
  exact ratio_le_of_bound A hc (h k n A (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) ha)

end Lee

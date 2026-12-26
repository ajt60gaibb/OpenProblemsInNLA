import Lee.WtCore
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Choose a uniform finite subdivision for continuation of the weighted density
statement, and a finite number of halvings to meet a prescribed accuracy.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Filter Topology

theorem dense_one_of_step {μ : Measure X} {n : ℕ} {ψ : X → ℝ}
    (h0 : DenseAt μ n ψ 0) {M : ℝ} (hM : 0 < M)
    (hstep : ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → |s-t| * M ≤ 1/8 →
      DenseAt μ n ψ s → DenseAt μ n ψ t) :
    DenseAt μ n ψ 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8*M)
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  have hd (j : ℕ) (hj : j ≤ N) : DenseAt μ n ψ ((j:ℝ)/N) := by
    induction j with
    | zero => simpa only [Nat.cast_zero, zero_div] using h0
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      apply hstep ((j:ℝ)/N) _ _ _ (ih hj')
      · exact ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hj')⟩
      · rw [Nat.cast_succ, ← sub_div, sub_add_cancel_left, abs_div, abs_neg, abs_one,
          abs_of_pos hn, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hn (by norm_num)]
        linarith
  simpa only [div_self hn.ne'] using hd N le_rfl

theorem iter_count {x ε : ℝ} (hx : 0 ≤ x) (he : 0 < ε) :
    ∃ k : ℕ, (1/2:ℝ)^k * x < ε := by
  rcases hx.eq_or_lt with h|h
  · exact ⟨0, by simpa [← h] using he⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (div_pos he h))).exists
  exact ⟨k,(lt_div_iff₀ h).mp hk⟩

end Lee.Phase.Wt

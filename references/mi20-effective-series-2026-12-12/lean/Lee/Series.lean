import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Telescoping approximations of the Lee constant

The first result applies to monotone approximants. The second argument gives
absolute summability and quantitative tails from a one-sided geometric error
estimate without any monotonicity assumption on the approximants.
-/

open Filter Topology

namespace Lee

theorem sums_of_mono {u : ℕ → ℝ} {a : ℝ} (hm : Monotone u)
    (ht : Tendsto u atTop (𝓝 a)) :
    HasSum (fun j => u (j+1) - u j) (a - u 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sub_nonneg.mpr (hm (Nat.le_succ j)))]
  simp_rw [Finset.sum_range_sub]
  exact ht.sub_const _

private theorem summable_geometric_error :
    Summable (fun j : ℕ => 3 * ((2:ℝ) ^ (j+2))⁻¹) := by
  have hs := (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹)
    (by norm_num) (by norm_num)).mul_left (3 * ((2:ℝ)⁻¹)^2)
  simpa only [← inv_pow, pow_add, mul_inv, mul_assoc, mul_comm, mul_left_comm] using hs

theorem increment_le_of_error {u : ℕ → ℝ} {a : ℝ}
    (he : ∀ j, 0 ≤ a - u j ∧ a - u j ≤ 3 * ((2:ℝ) ^ (j+2))⁻¹)
    (j : ℕ) : |u (j+1) - u j| ≤ 3 * ((2:ℝ) ^ (j+2))⁻¹ := by
  have h : 3 * ((2:ℝ) ^ (j+1+2))⁻¹ ≤ 3 * ((2:ℝ) ^ (j+2))⁻¹ := by
    simp only [← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (by omega)) (by norm_num)
  rw [abs_le]
  constructor <;> linarith [(he j).1, (he j).2, (he (j+1)).1, (he (j+1)).2]

theorem sums_of_error {u : ℕ → ℝ} {a : ℝ}
    (he : ∀ j, 0 ≤ a - u j ∧ a - u j ≤ 3 * ((2:ℝ) ^ (j+2))⁻¹) :
    HasSum (fun j => u (j+1) - u j) (a - u 0) := by
  have hs : Summable (fun j => u (j+1) - u j) :=
    summable_geometric_error.of_norm_bounded
      (fun j => by simpa only [Real.norm_eq_abs] using increment_le_of_error he j)
  have he0 : Tendsto (fun j => a - u j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      summable_geometric_error.tendsto_atTop_zero (fun j => (he j).1) (fun j => (he j).2)
  have hu : Tendsto u atTop (𝓝 a) := by
    simpa only [sub_sub_cancel, sub_zero] using he0.const_sub a
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [Finset.sum_range_sub]
  exact hu.sub_const _

theorem absolute_summability_of_error {u : ℕ → ℝ} {a : ℝ}
    (he : ∀ j, 0 ≤ a - u j ∧ a - u j ≤ 3 * ((2:ℝ) ^ (j+2))⁻¹) :
    Summable (fun j => |u (j+1) - u j|) :=
  (sums_of_error he).summable.abs

theorem truncation_error {u : ℕ → ℝ} {a : ℝ}
    (he : ∀ j, 0 ≤ a - u j ∧ a - u j ≤ 3 * ((2:ℝ) ^ (j+2))⁻¹)
    (j : ℕ) :
    let partialSum := u 0 + ∑ i ∈ Finset.range j, (u (i+1) - u i)
    0 ≤ a - partialSum ∧ a - partialSum ≤ 3 * ((2:ℝ) ^ (j+2))⁻¹ := by
  simpa only [Finset.sum_range_sub, add_sub_cancel] using he j

end Lee

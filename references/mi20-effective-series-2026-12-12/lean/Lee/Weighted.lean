import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace Lee

variable {α : Type*} (s : ℕ → Finset α)

/-- Mass assigned to each entry of the finite sample at level `i`. -/
def atomWeight (i : ℕ) : ℝ := ((2 : ℝ) ^ (i + 1))⁻¹ / (s i).card

theorem atomWeight_pos {i : ℕ} (h : (s i).Nonempty) : 0 < atomWeight s i := by
  have hc : 0 < (s i).card := Finset.card_pos.mpr h
  unfold atomWeight
  positivity

theorem atomWeight_nonneg (i : ℕ) : 0 ≤ atomWeight s i := by
  unfold atomWeight
  positivity

private theorem level_mass_le (i : ℕ) :
    (∑ _x ∈ s i, atomWeight s i) ≤ ((2 : ℝ) ^ (i + 1))⁻¹ := by
  by_cases h : (s i).Nonempty
  · have hc : ((s i).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr h).ne'
    rw [Finset.sum_const, nsmul_eq_mul, atomWeight, mul_div_cancel₀ _ hc]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    positivity

private theorem dyadic_mass (n : ℕ) :
    (∑ i ∈ Finset.range n, ((2 : ℝ) ^ (i + 1))⁻¹) = 1 - ((2 : ℝ) ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, mul_inv_rev]
    ring

/-- All occupied levels together carry at most unit mass. -/
theorem atomWeight_mass_le (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ∑ _x ∈ s i, atomWeight s i) ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ (i + 1))⁻¹ :=
      Finset.sum_le_sum (fun i _ => level_mass_le s i)
    _ = _ := dyadic_mass (k + 1)
    _ ≤ 1 := sub_le_self _ (by positivity)

end Lee

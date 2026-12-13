import Lee.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# From a finite witness to the power-mean series

The estimates below apply to finite samples of arbitrary types and cardinalities.
The upper and lower bounds on the sampled ratios are explicit hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace Lee

/-- Power mean over a finite grid. -/
def gridMoment {α : Type*} (s : Finset α) (R : α → ℝ) (D : ℕ) : ℝ :=
  ((∑ x ∈ s, R x ^ D) / s.card) ^ (D : ℝ)⁻¹

/-- Dyadic accuracy for the finite-grid step. -/
def gridTol (j : ℕ) : ℝ := ((2:ℝ)^(j+2))⁻¹

theorem gridTol_pos (j : ℕ) : 0 < gridTol j := by
  unfold gridTol
  positivity

/-- Sufficient power for a grid with at most `base ^ count` entries. -/
theorem grid_size_le {α : Type*} {s : Finset α} {base count D : ℕ} {K ε : ℝ}
    (hs : s.Nonempty) (hcard : s.card ≤ base ^ count)
    (hK : 0 ≤ K) (hε : 0 < ε)
    (hD : K * count * base / ε ≤ (D : ℝ)) :
    K * Real.log s.card ≤ D * ε := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hlb : Real.log base ≤ (base : ℝ) := by
    rcases (Nat.cast_nonneg (α := ℝ) base).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
    · exact (Real.log_le_sub_one_of_pos h).trans (sub_le_self _ zero_le_one)
  calc
    _ ≤ K * Real.log ((base : ℝ) ^ count) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hc (by exact_mod_cast hcard)) hK
    _ = K * count * Real.log base := by rw [Real.log_pow, mul_assoc]
    _ ≤ K * count * base := mul_le_mul_of_nonneg_left
      hlb (by positivity)
    _ ≤ _ := (div_le_iff₀ hε).mp hD

/-- Exponent from the grid whose independent coordinates each have `2*k+1` choices. -/
def gridPower (K : ℝ) (n k j : ℕ) : ℕ :=
  ⌈K * n * ((n:ℝ)+1) * (2*(k:ℝ)+1) / gridTol j⌉₊

theorem gridPower_ne_zero {K : ℝ} {n : ℕ} (hK : 0 < K) (hn : 0 < n) (k j : ℕ) :
    gridPower K n k j ≠ 0 := by
  apply Nat.ne_of_gt
  apply Nat.ceil_pos.mpr
  have he := gridTol_pos j
  positivity

theorem gridPower_size {α : Type*} {s : Finset α} {K : ℝ} {n k : ℕ}
    (hK : 0 ≤ K) (hs : s.Nonempty) (hcard : s.card ≤ (2*k+1)^(n*(n+1))) (j : ℕ) :
    K * Real.log s.card ≤ (gridPower K n k j : ℝ) * gridTol j := by
  apply grid_size_le hs hcard hK (gridTol_pos j)
  push_cast
  rw [← mul_assoc K (n:ℝ)]
  exact Nat.le_ceil _

/-- The extra loss from replacing an extremum by a power mean is at most `ε`
when the logarithm of the number of grid points is suitably dominated by `D`. -/
theorem grid_error {α : Type*} (s : Finset α) (R : α → ℝ) (D : ℕ)
    {a K ε : ℝ} (ha : a ≤ K) (hD : D ≠ 0)
    (hsize : K * Real.log s.card ≤ (D : ℝ) * ε)
    (hupper : ∀ x ∈ s, 0 ≤ R x ∧ R x ≤ a)
    (hlower : ∃ x ∈ s, a - R x ≤ 2 * ε) :
    0 ≤ a - gridMoment s R D ∧ a - gridMoment s R D ≤ 3 * ε := by
  obtain ⟨y, hy, hnear⟩ := hlower
  have hc : (0 : ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr (show s.Nonempty from ⟨y, hy⟩)
  have hc1 : (1 : ℝ) ≤ s.card := by
    exact_mod_cast Finset.card_pos.mpr (show s.Nonempty from ⟨y, hy⟩)
  have hd : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hn : ∀ x ∈ s, 0 ≤ R x ^ D := fun x hx => pow_nonneg (hupper x hx).1 _
  have hn' := div_nonneg (Finset.sum_nonneg hn) hc.le
  let M := gridMoment s R D
  have hm : 0 ≤ M := Real.rpow_nonneg hn' _
  have hp : M ^ D = (∑ x ∈ s, R x ^ D) / s.card :=
    Real.rpow_inv_natCast_pow hn' hD
  have ⟨hry, hya⟩ := hupper y hy
  constructor
  · apply sub_nonneg.mpr
    apply le_of_pow_le_pow_left₀ hD (hry.trans hya)
    rw [hp, div_le_iff₀ hc, mul_comm]
    simpa only [nsmul_eq_mul] using
      Finset.sum_le_card_nsmul s (fun x => R x ^ D) (a ^ D)
        (fun x hx => pow_le_pow_left₀ (hupper x hx).1 (hupper x hx).2 D)
  · let t := Real.log s.card / D
    have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hc1) hd.le
    have hmul : K * t ≤ ε := by
      unfold t
      rw [← mul_div_assoc, div_le_iff₀ hd]
      rwa [mul_comm ε]
    have hyt : R y * Real.exp (-t) ≤ M := by
      apply le_of_pow_le_pow_left₀ hD hm
      rw [mul_pow, hp, ← Real.exp_nat_mul, mul_neg,
        show (D : ℝ) * t = Real.log s.card from mul_div_cancel₀ _ hd.ne',
        Real.exp_neg, Real.exp_log hc, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (Finset.single_le_sum hn hy) hc.le
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) hry
    have hr := mul_le_mul_of_nonneg_right (hya.trans ha) ht
    change a - M ≤ _
    linarith

/-- The series and its error bound under the finite witness assumptions.
The grid type may vary with the index. -/
theorem grid_series {α : ℕ → Type*} (s : ∀ j, Finset (α j))
    (R : ∀ j, α j → ℝ) (D : ℕ → ℕ) {a K : ℝ} (ha : a ≤ K)
    (hD : ∀ j, D j ≠ 0)
    (hsize : ∀ j, K * Real.log (s j).card ≤ (D j : ℝ) * gridTol j)
    (hupper : ∀ j, ∀ x ∈ s j, 0 ≤ R j x ∧ R j x ≤ a)
    (hlower : ∀ j, ∃ x ∈ s j, a - R j x ≤ 2 * gridTol j) :
    let u := fun j => gridMoment (s j) (R j) (D j)
    (∀ j, 0 ≤ a - u j ∧ a - u j ≤ 3 * gridTol j) ∧
    HasSum (fun j => u (j+1) - u j) (a - u 0) ∧
    Summable (fun j => |u (j+1) - u j|) := by
  have he := fun j => grid_error (s j) (R j) (D j) ha (hD j) (hsize j) (hupper j) (hlower j)
  exact ⟨he, sums_of_error he, absolute_summability_of_error he⟩

/-- Specialization to the paper's sample-count bound and its explicit exponent.
Only the two inequalities on the grid values carry information about the target.
The lower bound supplies a witness at each level, so no additional nonemptiness is needed. -/
theorem gridPower_series {α : ℕ → Type*} (s : ∀ j, Finset (α j))
    (R : ∀ j, α j → ℝ) (n k : ℕ → ℕ) {a K : ℝ} (ha : a ≤ K) (hK : 0 < K)
    (hn : ∀ j, 0 < n j)
    (hcard : ∀ j, (s j).card ≤ (2 * k j + 1) ^ (n j * (n j + 1)))
    (hupper : ∀ j, ∀ x ∈ s j, 0 ≤ R j x ∧ R j x ≤ a)
    (hlower : ∀ j, ∃ x ∈ s j, a - R j x ≤ 2 * gridTol j) :
    let u := fun j => gridMoment (s j) (R j) (gridPower K (n j) (k j) j)
    (∀ j, 0 ≤ a - u j ∧ a - u j ≤ 3 * gridTol j) ∧
    HasSum (fun j => u (j+1) - u j) (a - u 0) ∧
    Summable (fun j => |u (j+1) - u j|) := by
  have hs : ∀ j, (s j).Nonempty := by
    intro j
    obtain ⟨x, hx, _⟩ := hlower j
    exact ⟨x, hx⟩
  exact grid_series s R (fun j => gridPower K (n j) (k j) j) ha
    (fun j => gridPower_ne_zero hK (hn j) (k j) j)
    (fun j => gridPower_size hK.le (hs j) (hcard j) j)
    hupper hlower

end Lee

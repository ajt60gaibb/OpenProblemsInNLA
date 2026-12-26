import Mathlib

namespace NLA.TR23.ThreeRank

open Filter
open scoped BigOperators Topology

private def binomialWeight (t i : ℕ) : ℕ := (6 * t).choose i * 5 ^ (6 * t - i)

private theorem binomialWeight_step (t i : ℕ) (hi : i < 6 * t) :
    binomialWeight t (i + 1) * (5 * (i + 1)) = binomialWeight t i * (6 * t - i) := by
  have hsub : 6 * t - i = (6 * t - (i + 1)) + 1 := by omega
  calc
    _ = ((6 * t).choose (i + 1) * (i + 1)) * 5 ^ (6 * t - i) := by
      rw [hsub, pow_succ]
      unfold binomialWeight
      ring
    _ = _ := by
      rw [Nat.choose_succ_right_eq]
      unfold binomialWeight
      ring

private theorem binomialWeight_max (t i : ℕ) : binomialWeight t i ≤ binomialWeight t t := by
  have hincr : MonotoneOn (binomialWeight t) (Set.Iic t) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro j _ _ hj
    have hj' : j + 1 ≤ t := hj
    have hjN : j < 6 * t := by omega
    have hc : 5 * (j + 1) ≤ 6 * t - j := by omega
    have hm := Nat.mul_le_mul_left (binomialWeight t j) hc
    rw [← binomialWeight_step t j hjN] at hm
    exact Nat.le_of_mul_le_mul_right hm (by positivity)
  have hdecr : AntitoneOn (binomialWeight t) (Set.Ici t) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro j hj
    by_cases hN : j < 6 * t
    · have hc : 6 * t - j ≤ 5 * (j + 1) := by omega
      have hm := Nat.mul_le_mul_left (binomialWeight t j) hc
      rw [← binomialWeight_step t j hN] at hm
      exact Nat.le_of_mul_le_mul_right hm (by positivity)
    · have hz := Nat.choose_eq_zero_of_lt (show 6 * t < j + 1 by omega)
      simp [binomialWeight, hz]
  rcases le_total i t with h | h
  · exact hincr (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h
  · exact hdecr (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

/-- The weighted binomial term with a 5-to-1 split dominates the average term. -/
theorem binomial_six_choose_lower (t : ℕ) :
    6 ^ (6 * t) ≤ (6 * t + 1) * (6 * t).choose t * 5 ^ (5 * t) := by
  have hsum : 6 ^ (6 * t) = ∑ i ∈ Finset.range (6 * t + 1), binomialWeight t i := by
    simpa [binomialWeight, mul_comm] using add_pow (1 : ℕ) 5 (6 * t)
  have hsub : 6 * t - t = 5 * t := by omega
  calc
    _ = ∑ i ∈ Finset.range (6 * t + 1), binomialWeight t i := hsum
    _ ≤ ∑ _i ∈ Finset.range (6 * t + 1), binomialWeight t t :=
      Finset.sum_le_sum fun i _ ↦ binomialWeight_max t i
    _ = _ := by simp [binomialWeight, hsub, mul_assoc]

private noncomputable def exchangeRate : ℝ := (62 ^ 5 * (25 / 2) * 6 ^ 6) / (74 ^ 6 * 5 ^ 5)

private theorem one_lt_exchangeRate : 1 < exchangeRate := by norm_num [exchangeRate]

private theorem eventual_polynomial_loss : ∀ᶠ t : ℕ in atTop,
    (18 * (t : ℝ) + 1) * (18 * (t : ℝ) + 1) * (6 * (t : ℝ) + 1) < exchangeRate ^ t := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 3 one_lt_exchangeRate).eventually_lt_const
    (show (0 : ℝ) < 1 / 2527 by norm_num)
  filter_upwards [hh, eventually_ge_atTop (1 : ℕ)] with t hratio ht
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hr : 0 < exchangeRate ^ t := pow_pos (zero_lt_one.trans one_lt_exchangeRate) _
  have hsmall := (div_lt_iff₀ hr).mp hratio
  have h18 : 18 * (t : ℝ) + 1 ≤ 19 * (t : ℝ) := by linarith
  calc
    _ ≤ (19 * (t : ℝ)) * (19 * (t : ℝ)) * (7 * (t : ℝ)) :=
      mul_le_mul (mul_le_mul h18 h18 (by positivity) (by positivity))
        (by linarith) (by positivity) (by positivity)
    _ = 2527 * (t : ℝ) ^ 3 := by ring
    _ < _ := by linarith

/-- The interpolation overhead is eventually smaller than the saving of the
binomial batch when the auxiliary subrank grows at rate at least `25/2`. -/
theorem eventually_exchange_cost_lt : ∀ᶠ t : ℕ in atTop, ∀ q : ℕ,
    (25 / 2 : ℝ) ^ t ≤ q →
    (18 * t + 1) * ((18 * t + 1) * 74 ^ (6 * t)) < ((6 * t).choose t * q) * 62 ^ (5 * t) := by
  filter_upwards [eventual_polynomial_loss] with t ht q hq
  have hN : (6 : ℝ) ^ (6 * t) ≤
      (6 * (t : ℝ) + 1) * ((6 * t).choose t : ℝ) * (5 : ℝ) ^ (5 * t) := by
    exact_mod_cast binomial_six_choose_lower t
  have hp : 0 < (74 : ℝ) ^ (6 * t) * (5 : ℝ) ^ (5 * t) := by positivity
  have hratio : exchangeRate ^ t * ((74 : ℝ) ^ (6 * t) * (5 : ℝ) ^ (5 * t)) =
      (62 : ℝ) ^ (5 * t) * (25 / 2 : ℝ) ^ t * (6 : ℝ) ^ (6 * t) := by
    simp only [exchangeRate, div_pow, mul_pow, ← pow_mul]
    exact div_mul_cancel₀ _ hp.ne'
  have hmain := (mul_lt_mul_of_pos_right ht hp).trans_eq hratio
  have h62 : 0 ≤ (62 : ℝ) ^ (5 * t) := by positivity
  have hq' : (25 / 2 : ℝ) ^ t * (6 : ℝ) ^ (6 * t) ≤
      (q : ℝ) * ((6 * (t : ℝ) + 1) * ((6 * t).choose t : ℝ) * (5 : ℝ) ^ (5 * t)) :=
    mul_le_mul hq hN (by positivity) (by positivity)
  have hlast := hmain.trans_le (show (62 : ℝ) ^ (5 * t) * (25 / 2 : ℝ) ^ t * (6 : ℝ) ^ (6 * t) ≤
      (62 : ℝ) ^ (5 * t) * ((q : ℝ) * ((6 * (t : ℝ) + 1) * ((6 * t).choose t : ℝ) * (5 : ℝ) ^ (5 * t))) by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq' h62)
  have hcancel : 0 < (6 * (t : ℝ) + 1) * (5 : ℝ) ^ (5 * t) := by positivity
  have hh : (18 * (t : ℝ) + 1) * ((18 * (t : ℝ) + 1) * (74 : ℝ) ^ (6 * t)) <
      (((6 * t).choose t : ℝ) * q) * (62 : ℝ) ^ (5 * t) := by
    apply (mul_lt_mul_iff_right₀ hcancel).mp
    convert hlast using 1 <;> ring
  exact_mod_cast hh

end NLA.TR23.ThreeRank

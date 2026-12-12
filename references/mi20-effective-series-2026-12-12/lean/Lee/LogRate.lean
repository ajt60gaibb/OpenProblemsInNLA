import Lee.Normalized
import Lee.PowerMean

/-!
The proposed logarithmic estimate on fixed-order constants implies
a prescribed order at each accuracy. The estimate is a parameter here and a theorem in Unrestricted.lean.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Direct

/-- The order estimate in the manuscript, exposed as a hypothesis. -/
def OrderRate (m : ℕ) (p : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    sharp m p ^ p - fixed m n p ^ p ≤ 10^12 * (m:ℝ)^2 / Real.log (n:ℝ)

/-- The extra two ensure that the order satisfies the domain of the estimate. -/
def order (m j : ℕ) : ℕ :=
  ⌈Real.exp (10^12 * (m:ℝ)^2 / gridTol j)⌉₊ + 2

theorem order_ge_two (m j : ℕ) : 2 ≤ order m j := Nat.le_add_left _ _

theorem order_pos (m j : ℕ) : 1 ≤ order m j := le_trans (by decide) (order_ge_two m j)

theorem log_order (m j : ℕ) :
    10^12 * (m:ℝ)^2 / Real.log (order m j : ℝ) ≤ gridTol j := by
  have hn : 1 < (order m j : ℝ) := by exact_mod_cast order_ge_two m j
  have hd : 0 < Real.log (order m j : ℝ) := Real.log_pos hn
  let t : ℝ := 10^12 * (m:ℝ)^2 / gridTol j
  have he : Real.exp t ≤ (order m j : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast (Nat.le_add_right ⌈Real.exp t⌉₊ 2)
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hl
  rw [div_le_iff₀ hd, mul_comm (gridTol j)]
  exact (div_le_iff₀ (gridTol_pos j)).mp hl

/-- Raising to an exponent at least one increases gaps above one. -/
theorem sub_le_rpow_sub {x y p : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hp : 1 ≤ p) :
    y - x ≤ y ^ p - x ^ p := by
  have hx0 := zero_lt_one.trans_le hx
  have hy0 := hx0.trans_le hxy
  have h := sub_nonneg.mpr hp
  calc
    y - x ≤ x ^ (p - 1) * (y - x) :=
      le_mul_of_one_le_left (sub_nonneg.mpr hxy) (Real.one_le_rpow hx h)
    _ = x ^ (p - 1) * y - x ^ (p - 1) * x := mul_sub _ _ _
    _ ≤ y ^ (p - 1) * y - x ^ (p - 1) * x :=
      sub_le_sub (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx0.le hxy h) hy0.le) le_rfl
    _ = y ^ p - x ^ p := by
      rw [← Real.rpow_add_one hy0.ne', ← Real.rpow_add_one hx0.ne', sub_add_cancel]

theorem order_gap {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (rate : OrderRate m p) (j : ℕ) : sharp m p - fixed m (order m j) p ≤ gridTol j := by
  have hm' : 1 ≤ m := le_trans (by decide) hm
  have hf : fixed m (order m j) p ≤ sharp m p := by
    rw [fixed_eq_sharpThrough _ _ (zero_lt_one.trans hp).ne']
    exact sharpThrough_le_sharp hm' hp.le hp'.le _
  exact (sub_le_rpow_sub (one_le_fixed hm' (order_pos _ _) hp.le hp'.le) hf hp.le).trans
    ((rate _ (order_ge_two m j)).trans (log_order m j))

open Filter

/-- Divergence of the order sequence follows from its definition alone. -/
theorem order_tendsto {m : ℕ} (hm : 1 ≤ m) : Tendsto (order m) atTop atTop := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have ht : Tendsto (fun j : ℕ => 10^12 * (m:ℝ)^2 / gridTol j) atTop atTop := by
    simp only [gridTol, div_inv_eq_mul]
    exact Tendsto.const_mul_atTop (by positivity)
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp
        (tendsto_add_atTop_nat 2))
  exact (tendsto_add_atTop_nat 2).comp (tendsto_nat_ceil_atTop.comp
    (Real.tendsto_exp_atTop.comp ht))

end Lee.Direct

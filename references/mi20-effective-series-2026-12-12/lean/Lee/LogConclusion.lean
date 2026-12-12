import Lee.SizeProduct
import Lee.EndpointGap
import Lee.SquareExample
import Lee.DirectSeries

/-!
The logarithmic order estimate holds directly for a range of orders and
for exponents near either endpoint. Outside these ranges the last result
reduces the estimate to a finite-order approximation at each tolerance.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Cost
variable {m n : ℕ} {p : ℝ}

/-- The target at one specified order. -/
def AtOrder (m n : ℕ) (p : ℝ) : Prop :=
  sharp m p ^ p - fixed m n p ^ p ≤ 10^12 * (m:ℝ)^2 / Real.log (n:ℝ)

private theorem convert_bound (hn : 2 ≤ n) {x y : ℝ}
    (hxy : x ≤ Real.sqrt m * y)
    (h : Real.log (n:ℝ) * y ≤ 10^12 * (m:ℝ) * Real.sqrt m) :
    x ≤ 10^12 * (m:ℝ)^2 / Real.log (n:ℝ) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  rw [le_div_iff₀ hl]
  calc
    _ ≤ Real.sqrt m * y * Real.log (n:ℝ) := mul_le_mul_of_nonneg_right hxy hl.le
    _ = Real.log (n:ℝ) * y * Real.sqrt m := by ring
    _ ≤ 10^12 * (m:ℝ) * Real.sqrt m * Real.sqrt m :=
      mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

/-- This part of the logarithmic estimate uses only the interpolation bound. -/
theorem moderate (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 1 < p) (hp' : p < 2)
    (h : Real.log (n:ℝ) ≤ 10^12 * (m:ℝ) * Real.sqrt m) : AtOrder m n p := by
  have hm' : 1 ≤ m := by omega
  have hf := one_le_fixed hm' (show 1 ≤ n by omega) hp.le hp'.le
  have hh := Real.rpow_nonneg (zero_le_one.trans hf) p
  apply convert_bound (m := m) (y := 1) hn
  · rw [mul_one]
    exact (sub_le_self _ hh).trans (sharp_power_sqrt hm' hp hp')
  · rwa [mul_one]

/-- At fixed m and n, both ends of the interval are controlled independently
of any postulated dimension reduction. -/
theorem near_boundary (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 1 < p) (hp' : p < 2)
    (h : Real.log (n:ℝ) * Real.log (m:ℝ) * min (p-1) (2-p) ≤
      10^12 * (m:ℝ) * Real.sqrt m) : AtOrder m n p := by
  have hm' : 1 ≤ m := by omega
  rcases le_total m n with hmn | hnm
  · have hb := endpoint_gap hm' hmn hp hp' (square_example hm')
    rw [mul_assoc] at hb h
    exact convert_bound hn hb h
  · apply moderate hm hn hp hp'
    have hnn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hmm : (1:ℝ) ≤ m := by exact_mod_cast hm'
    calc
      _ ≤ (n:ℝ) - 1 := Real.log_le_sub_one_of_pos hnn
      _ ≤ (n:ℝ) := sub_le_self _ zero_le_one
      _ ≤ (m:ℝ) := by exact_mod_cast hnm
      _ ≤ 10^12 * (m:ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hmm)

/-- From approximation at the prescribed order to every order by monotonicity. -/
theorem of_cost (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : ∀ e : ℝ, 0 < e → e < 1 → sharp m p ^ p - fixed m (cost m e) p ^ p ≤ 2*e) :
    Lee.Direct.OrderRate m p := by
  intro n hn
  by_cases hsmall : Real.log (n:ℝ) ≤ 10^12 * (m:ℝ) * Real.sqrt m
  · exact moderate hm hn hp hp' hsmall
  have hm' : 1 ≤ m := by omega
  have hmm : (1:ℝ) ≤ m := by exact_mod_cast hm'
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  let a := 5 * 10^11 * (m:ℝ) * Real.sqrt m
  have ha : 0 < a := by unfold a; positivity
  let e := a / Real.log (n:ℝ)
  have he : 0 < e := div_pos ha hl
  have he' : e < 1 := by
    apply (div_lt_one hl).mpr
    have hh : 2 * a = 10^12 * (m:ℝ) * Real.sqrt m := by unfold a; ring
    linarith
  have hk : (0:ℝ) < cost m e := by exact_mod_cast cost_pos hm e
  have hn0 := zero_lt_one.trans hn'
  have hk_le : cost m e ≤ n := by
    have hc : Real.log (cost m e : ℝ) ≤ Real.log (n:ℝ) := by
      refine (cost_log hm he he').trans ?_
      change a / e ≤ Real.log (n:ℝ)
      rw [div_le_iff₀ he, show e = _ from rfl, mul_div_cancel₀ _ hl.ne']
    have hh := Real.exp_le_exp.mpr hc
    rw [Real.exp_log hk, Real.exp_log hn0] at hh
    exact_mod_cast hh
  have hfn := one_le_fixed hm' (cost_pos hm e) hp.le hp'.le
  have hf := Real.rpow_le_rpow (zero_le_one.trans hfn)
    (fixed_mono hm' hp.le hp'.le hk_le) (zero_le_one.trans hp.le)
  calc
    _ ≤ sharp m p ^ p - fixed m (cost m e) p ^ p := sub_le_sub_left hf _
    _ ≤ 2 * e := h e he he'
    _ = 10^12 * (m:ℝ) * Real.sqrt m / Real.log (n:ℝ) := by unfold e a; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hl.le
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith⟩) (by positivity)

end Lee.Cost

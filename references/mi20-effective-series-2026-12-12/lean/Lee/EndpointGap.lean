import Lee.SquareLower
import Lee.Sizes

/-!
Quantitative estimates at both endpoints. Interpolation supplies the upper
envelope. A quadratic witness at order m and a scalar witness give the lower
envelopes at all orders n ≥ m.
-/
set_option autoImplicit false
noncomputable section
namespace Lee
variable {m n : ℕ} {p : ℝ}

theorem sharp_power_bound (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    sharp m p ^ p ≤ ((1+Real.sqrt (m:ℝ))/2)^(p-1) := by
  let c := (1+Real.sqrt (m:ℝ))/2
  have hc : 0 ≤ c := by unfold c; positivity
  have hp₀ := zero_lt_one.trans hp
  have hu : sharp m p ≤ c ^ (1 - 1 / p) :=
    sharp_le (Real.rpow_nonneg hc _)
      (fun A => NLA.MI20.mi20_global_hadamard_bound hm hp hp' A)
  refine (Real.rpow_le_rpow (sharp_nonneg hm hp hp') hu hp₀.le).trans_eq ?_
  rw [← Real.rpow_mul hc, sub_mul, one_mul, div_mul_cancel₀ _ hp₀.ne']

private theorem chord_bound (hm : 1 ≤ m) (hp' : p < 2) :
    ((1+Real.sqrt (m:ℝ))/2)^(p-1) ≤ Real.sqrt m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs := Real.one_le_sqrt.mpr hm'
  have hc : 1 ≤ (1+Real.sqrt (m:ℝ))/2 := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le hc (show p-1 ≤ 1 by linarith)).trans ?_
  rw [Real.rpow_one]
  linarith

theorem sharp_power_sqrt (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    sharp m p ^ p ≤ Real.sqrt m :=
  (sharp_power_bound hm hp hp').trans (chord_bound hm hp')

theorem endpoint_gap (hm : 1 ≤ m) (hmn : m ≤ n) (hp : 1 < p) (hp' : p < 2)
    (example2 : ∃ A : Tuple m m, 0 < den 2 A ∧
      num 2 A ^ 2 = ((1 + Real.sqrt (m:ℝ)) / 2) * den 2 A ^ 2) :
    sharp m p ^ p - fixed m n p ^ p ≤ Real.sqrt m * Real.log (m:ℝ) * min (p-1) (2-p) := by
  let c := (1+Real.sqrt (m:ℝ))/2
  let t := min (p-1) (2-p)
  have ht : 0 ≤ t := le_min (by linarith) (by linarith)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm'
  have hs := Real.one_le_sqrt.mpr hm'
  have hc : 1 ≤ c := by unfold c; linarith
  have hc0 := zero_le_one.trans hc
  have hcm : c ≤ (m:ℝ) := by
    have hu : Real.sqrt (m:ℝ) ≤ m := Real.sqrt_le_iff.mpr ⟨hm0.le, by nlinarith⟩
    unfold c
    linarith
  have hlo : c^(p-1) * (m:ℝ)^(-t) ≤ fixed m n p ^ p := by
    unfold t
    rcases le_total (p-1) (2-p) with h|h
    · rw [min_eq_left h, Real.rpow_neg hm0.le, ← div_eq_mul_inv]
      refine le_trans ?_ (Real.one_le_rpow (one_le_fixed hm (hm.trans hmn) hp.le hp'.le)
        (zero_le_one.trans hp.le))
      exact (div_le_one (Real.rpow_pos_of_pos hm0 _)).mpr
        (Real.rpow_le_rpow hc0 hcm (sub_nonneg.mpr hp.le))
    · rw [min_eq_right h]
      exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hc (show p-1 ≤ p/2 by linarith))
        (Real.rpow_le_rpow_of_exponent_le hm' (show -(2-p) ≤ p/2-1 by linarith))
        (Real.rpow_nonneg hm0.le _) (Real.rpow_nonneg hc0 _)).trans
        (square_lower hm hmn hp.le hp'.le example2)
  have hex : 1 - (m:ℝ)^(-t) ≤ Real.log (m:ℝ) * t := by
    rw [Real.rpow_def_of_pos hm0, mul_neg]
    linarith [Real.add_one_le_exp (-(Real.log (m:ℝ) * t))]
  calc
    _ ≤ c^(p-1) - c^(p-1) * (m:ℝ)^(-t) := sub_le_sub (sharp_power_bound hm hp hp') hlo
    _ = c^(p-1) * (1-(m:ℝ)^(-t)) := by ring
    _ ≤ c^(p-1) * (Real.log (m:ℝ) * t) := mul_le_mul_of_nonneg_left hex (Real.rpow_nonneg hc0 _)
    _ ≤ Real.sqrt m * (Real.log (m:ℝ) * t) := mul_le_mul_of_nonneg_right
      (chord_bound hm hp') (mul_nonneg (Real.log_nonneg hm') ht)
    _ = _ := (mul_assoc _ _ _).symm

end Lee

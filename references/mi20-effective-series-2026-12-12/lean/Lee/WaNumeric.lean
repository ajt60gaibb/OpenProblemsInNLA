import Lee.WaDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit bounds on the boundary and localization scales in the bidisk estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.Phase.Wt
open Real

variable {H : ℕ}

theorem pad_pos (hH : 4 ≤ H) : 0 < pad H := by
  have hh : 0 < H := by omega
  unfold pad
  positivity

theorem radius_small (hH : 4 ≤ H) :
    0 < 1 / (k H:ℝ) ∧ 1 / (k H:ℝ) ≤ pad H ∧ pad H ≤ 1 := by
  have hh : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hh' : 0 < H := by omega
  have h2 : (1:ℝ) ≤ (H:ℝ)^2 := by nlinarith
  unfold k pad
  push_cast
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_,
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (H:ℝ))]

theorem edge_bound {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x)
    (h : x ≤ 1 + 1/(k:ℝ)) : x ^ (2*k) ≤ 10 := by
  have hk' : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have he : x ≤ Real.exp (1 / (k:ℝ)) :=
    h.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
  apply (pow_le_pow_left₀ hx he (2*k)).trans
  rw [mul_comm (2:ℕ), pow_mul, ← Real.exp_nat_mul, mul_one_div, div_self hk']
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2).trans (by norm_num)

private theorem lower_pad_log {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    s / 2 ≤ Real.log (1+s) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1+s))
  rw [Real.log_inv] at h
  have h' : (1+s)⁻¹ ≤ 1 - s/2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith

private theorem scale_log (hH : 4 ≤ H) :
    390625 * (H:ℝ)^2 ≤ 2 * ((k H:ℝ)*Real.log (1+pad H)) := by
  have hh : 0 < H := by omega
  have he : (k H:ℝ) * pad H = 390625 * (H:ℝ)^2 := by
    unfold k pad
    push_cast
    field_simp
    ring
  have ht := mul_le_mul_of_nonneg_left
    (lower_pad_log (pad_pos hH) (radius_small hH).2.2) (Nat.cast_nonneg (k H) : (0:ℝ) ≤ _)
  linarith

theorem numerical (hH : 4 ≤ H) :
    1000 * (2 * ((10:ℝ) / pad H)^2 + 1) / ((1 + pad H)^(k H))^2 <
      (1 / (k H:ℝ) / 64)^8 := by
  have hs := pad_pos hH
  have hs' := (radius_small hH).2.2
  have hh : 0 < H := by omega
  have hh' : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hk : 0 < (k H:ℝ) := by unfold k; positivity
  have h1 : (1:ℝ) ≤ 10 / pad H := (le_div_iff₀ hs).mpr (by linarith)
  have he : 2 * ((10:ℝ) / pad H)^2 + 1 ≤ 3 * ((10:ℝ) / pad H)^2 := by nlinarith
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1000)) (sq_nonneg _))
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_div (by norm_num) hs.ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div (by positivity) (by norm_num),
    Real.log_div one_ne_zero hk.ne', Real.log_one]
  have hlogK : Real.log (k H:ℝ) = 4 * (Real.log 100 + Real.log H) := by
    unfold k
    push_cast
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
    norm_num
  have hlogS : Real.log (pad H) = -(Real.log 256 + 2 * Real.log H) := by
    unfold pad
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [hlogK, hlogS]
  push_cast
  have hb : (H:ℝ) ≤ (H:ℝ)^2 := by nlinarith
  linarith only [hh', hb, scale_log hH,
    Real.log_le_sub_one_of_pos (show (0:ℝ) < H by positivity),
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num),
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num),
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num),
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 256 by norm_num),
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num),
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 64 by norm_num)]

end Lee.Phase.Wt

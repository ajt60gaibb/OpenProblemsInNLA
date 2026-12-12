import Lee.Sizes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Numerical bound on the matrix order in the proposed pencil approximation.
This file only estimates the prescribed integer parameters.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Cost

def nu (m : ℕ) (e : ℝ) : ℝ := e / (Paper.K m * (1 + 2 * Paper.K m))
def bandwidth (m : ℕ) (e : ℝ) : ℕ := ⌈200 / Real.sqrt (nu m e)⌉₊
def tau (m : ℕ) (e : ℝ) : ℝ := ((2:ℝ)^(4 * bandwidth m e))⁻¹ * nu m e / 2
def pencilParameter (m : ℕ) (e : ℝ) : ℕ := ⌈((10:ℝ)^8 / tau m e)^2⌉₊
def block (m : ℕ) (e : ℝ) : ℕ := 4 * (10^6 * pencilParameter m e)^1000000

variable {m : ℕ} {e : ℝ}

theorem nu_pos (hm : 2 ≤ m) (he : 0 < e) : 0 < nu m e := by
  have := Paper.K_pos hm
  unfold nu
  positivity

theorem nu_le (hm : 2 ≤ m) (he' : e < 1) : nu m e ≤ 1 / 25 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : 18 ≤ Paper.K m := by unfold Paper.K; linarith
  have hk' := Paper.K_pos hm
  unfold nu
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem bandwidth_lower (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    (1000 : ℝ) ≤ bandwidth m e := by
  have hs := Real.sqrt_pos.mpr (nu_pos hm he)
  have hl : Real.sqrt (nu m e) ≤ 1/5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [nu_le hm he']⟩
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ hs]
  linarith

private theorem log_nu (hm : 2 ≤ m) (he : 0 < e) :
    -Real.log (nu m e) ≤ (bandwidth m e : ℝ) / 100 := by
  have hs := Real.sqrt_pos.mpr (nu_pos hm he)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt (nu_pos hm he).le] at hl
  have hb : 200 / Real.sqrt (nu m e) ≤ bandwidth m e := Nat.le_ceil _
  rw [div_eq_mul_inv] at hb
  linarith

theorem tau_pos (hm : 2 ≤ m) (he : 0 < e) : 0 < tau m e := by
  have := nu_pos hm he
  unfold tau
  positivity

private theorem tau_le (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) : tau m e ≤ 1 := by
  have ht : ((2 : ℝ) ^ (4 * bandwidth m e))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hs := mul_le_mul_of_nonneg_right ht (nu_pos hm he).le
  unfold tau
  linarith [nu_le hm he']

theorem parameter_pos (hm : 2 ≤ m) (he : 0 < e) : 0 < pencilParameter m e := by
  have := tau_pos hm he
  apply Nat.ceil_pos.mpr
  positivity

private theorem log_ceil {t : ℝ} (ht : 1 ≤ t) :
    Real.log (⌈t⌉₊ : ℝ) ≤ 1 + Real.log t := by
  have ht0 : 0 < t := by linarith
  have hb : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one ht0.le]
  have hl := Real.log_le_log (ht0.trans_le (Nat.le_ceil _)) hb
  rw [Real.log_mul (by norm_num) ht0.ne'] at hl
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem log_parameter (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    Real.log (pencilParameter m e : ℝ) ≤ 7 * (bandwidth m e : ℝ) := by
  have ht := tau_pos hm he
  have hν := nu_pos hm he
  have h : 1 ≤ ((10:ℝ)^8 / tau m e)^2 :=
    one_le_pow₀ ((one_le_div ht).mpr ((tau_le hm he he').trans (by norm_num)))
  have hb := log_ceil h
  rw [Real.log_pow, Real.log_div (by positivity) ht.ne', Real.log_pow,
    tau, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) hν.ne', Real.log_inv, Real.log_pow] at hb
  push_cast at hb
  have h2 : Real.log 2 ≤ 5/6 := by
    have hs : Real.sqrt 2 ≤ 17/12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num))
    rw [Real.log_sqrt (by norm_num)] at hl
    linarith
  have h10 : Real.log 10 ≤ 9 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]
  unfold pencilParameter tau
  linarith [bandwidth_lower hm he he', log_nu hm he,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (bandwidth m e))]

private theorem log_power (P d : ℕ) (hP : 0 < P) :
    Real.log (((4 * (10^6 * P)^d : ℕ) : ℝ) + 2) ≤ 5 + d * (54 + Real.log (P:ℝ)) := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have h1 : (1:ℝ) ≤ (10^6 * (P:ℝ))^d :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hp)
  push_cast
  rw [show (1000000:ℝ) = 10^6 by norm_num]
  have h2 : 4 * (10^6 * (P:ℝ))^d + 2 ≤ 6 * (10^6 * (P:ℝ))^d := by linarith
  apply (Real.log_le_log (by positivity) h2).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  apply add_le_add
  · linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

theorem block_log_strong (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    Real.log ((block m e : ℝ) + 2) ≤ 8 * 10^6 * (bandwidth m e : ℝ) := by
  apply (log_power _ _ (parameter_pos hm he)).trans
  push_cast
  linarith [log_parameter hm he he', bandwidth_lower hm he he']

theorem block_log (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    Real.log ((block m e : ℝ) + 2) ≤ 9 * 10^6 * (bandwidth m e : ℝ) := by
  linarith [block_log_strong hm he he', bandwidth_lower hm he he']

end Lee.Cost

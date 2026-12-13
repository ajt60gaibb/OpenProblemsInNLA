import Lee.Assemble

/-! The tapered pair construction fits into the prescribed order, with
relative loss small enough for the target additive error. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cost
variable {m : ℕ} {e : ℝ}

theorem depth_ge (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) : 2 ≤ depth m e := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hx : (1:ℝ) ≤ Paper.K m / e := by
    rw [le_div_iff₀ he, Paper.K]
    linarith
  have hh : (2:ℝ) ≤ (depth m e : ℝ) :=
    le_trans (by linarith [Real.one_le_sqrt.mpr hx] : (2:ℝ) ≤ 2 * Real.sqrt (Paper.K m / e))
      (Nat.le_ceil _)
  exact_mod_cast hh

theorem depth_loss (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    4/(depth m e : ℝ)^2 * Paper.K m ≤ e := by
  have hk := Paper.K_pos hm
  have hpos : (0:ℝ) < depth m e := by
    exact_mod_cast (show 0 < depth m e by have := depth_ge hm he he'; omega)
  have hc : 2 * Real.sqrt (Paper.K m / e) ≤ (depth m e : ℝ) := Nat.le_ceil _
  have hs := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, Real.sq_sqrt (div_pos hk he).le, ← mul_div_assoc, div_le_iff₀ he] at hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

private theorem fit {m n d : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    Taper.size m n d ≤ (d+1)*n*((m-1)*n)^d := by
  have hb : 0 < (m-1)*n := Nat.mul_pos (by omega) hn
  rw [Taper.size, mul_comm (((m-1)*n)^(d-1)) n, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ d))
    (Nat.pow_le_pow_right hb (Nat.sub_le _ _))

theorem transfer_size (hm : 2 ≤ m) (_he : 0 < e) (_he' : e < 1) :
    Taper.size m (block m e + 2) (depth m e) ≤ cost m e :=
  fit hm (Nat.succ_pos _)

end Lee.Cost

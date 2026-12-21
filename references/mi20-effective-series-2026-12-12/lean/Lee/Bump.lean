import Lee.TaperDefs

/-!
The discrete quadratic weights have a fourth-degree squared norm.
Two polynomial antiderivatives evaluate the total and the loss from
averaging adjacent terms, including the zero endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Taper

private def totalUntil (L i : ℝ) :=
  L^2*i*(i-1)*(2*i-1)/6 - L*i^2*(i-1)^2/2 +
    i*(i-1)*(2*i-1)*(3*i^2-3*i-1)/30

private def lossUntil (L i : ℝ) :=
  ((L-1)^2*i - 2*(L-1)*i*(i-1) + 4*i*(i-1)*(2*i-1)/6)/4 -
    (i*(L-i))^2/2

theorem total_eq (L : ℕ) : total L = ((L:ℝ)^5-L)/30 := by
  let f : ℕ → ℝ := fun i => totalUntil L i
  have h (i : ℕ) : bump L i ^ 2 = f (i+1) - f i := by
    simp only [bump, f, totalUntil, Nat.cast_add, Nat.cast_one]
    ring
  unfold total
  simp_rw [h]
  rw [Finset.sum_range_sub]
  simp only [f, totalUntil, Nat.cast_zero]
  ring

theorem loss_eq (L : ℕ) : total L - gain L = ((L:ℝ)^3-L)/12 := by
  let f : ℕ → ℝ := fun i => lossUntil L i
  have h (i : ℕ) : bump L i ^ 2 - ((bump L (i+1) + bump L i)/2)^2 =
      f (i+1) - f i := by
    simp only [bump, f, lossUntil, Nat.cast_add, Nat.cast_one]
    ring
  rw [total, gain, ← Finset.sum_sub_distrib]
  simp_rw [h]
  rw [Finset.sum_range_sub]
  simp only [f, lossUntil, Nat.cast_zero]
  ring

theorem total_pos {L : ℕ} (hL : 2 ≤ L) : 0 < total L := by
  have hl : (1:ℝ) < L := by exact_mod_cast hL
  rw [total_eq]
  have h : (L:ℝ) ^ 1 < (L:ℝ)^5 := pow_lt_pow_right₀ hl (by decide)
  rw [pow_one] at h
  exact div_pos (sub_pos.mpr h) (by norm_num)

theorem gain_lower {L : ℕ} (hL : 2 ≤ L) :
    (1 - 4/(L:ℝ)^2) * total L ≤ gain L := by
  have hl : (1:ℝ) < L := by exact_mod_cast hL
  have hpos : (0:ℝ) < L := zero_lt_one.trans hl
  have hnu : 0 ≤ (L:ℝ)^2-1 := by nlinarith
  have hh : total L - gain L ≤ 4/(L:ℝ)^2 * total L := by
    rw [loss_eq, total_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h : 0 ≤ (L:ℝ) * ((L:ℝ)^2-1) * (3*(L:ℝ)^2+8) := by positivity
    linarith
  linarith

end Lee.Taper

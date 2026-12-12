import Lee.BiDef
import Lee.PhaseAngle

/-!
The normalized determinant has a phase defined modulo the order of the matrix.
The following power identity separates that algebraic statement from lifting
the phase continuously along a semicircle.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase

private theorem unit_add (a b : ℝ) : q a * q b = q (a+b) := by
  rw [q, q, q, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem unit_pow (a : ℝ) (n : ℕ) : q a ^ n = q ((n:ℝ) * a) := by
  rw [q, q, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

private theorem unit_sum {N : ℕ} (a : Fin N → ℝ) :
    (∏ i, q (a i)) = q (∑ i, a i) := by
  simp only [q, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

private theorem unit_bracket (H : ℕ) (x θ : ℝ) :
    (q θ)⁻¹ * bracket H x θ =
      (‖bracket H x θ‖ : ℂ) * q (-θ + beta H x θ) := by
  have hn : q (-θ) = (q θ)⁻¹ := by
    rw [q, q, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  have hb : (‖bracket H x θ‖ : ℂ) * q (beta H x θ) = bracket H x θ :=
    Complex.norm_mul_exp_arg_mul_I _
  rw [← unit_add, hn, mul_left_comm (‖bracket H x θ‖ : ℂ), hb]

/-- Equality of the two N-th powers. No branch choice is needed at this step. -/
theorem phase_power {H N : ℕ} (hN : 0 < N) (hH : 4 ≤ H) {M : Mat N}
    (hm : M.IsHermitian) (_hval : ∀ i, |hm.eigenvalues i| ≤ 2) {θ : ℝ}
    (_ht : θ ∈ Set.Icc (0:ℝ) Real.pi) {z : ℂ}
    (hz : z^N = (∏ i, (q θ)⁻¹ * bracket H (hm.eigenvalues i) θ)^(deg H - k H)) :
    (q θ ^ deg H * z)^N = ((‖z‖ : ℂ) * q (wave H hm θ))^N := by
  have hn : ‖z‖ ^ N = (∏ i, ‖bracket H (hm.eigenvalues i) θ‖) ^ (deg H - k H) := by
    have hh := congrArg (fun w : ℂ => ‖w‖) hz
    have hq : ‖q θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simpa only [norm_pow, norm_prod, norm_mul, norm_inv, hq, inv_one, one_mul] using hh
  have hh : (deg H:ℝ) * θ * N +
      ((deg H - k H : ℕ) : ℝ) * (∑ i, (-θ + beta H (hm.eigenvalues i) θ))
      = (N:ℝ) * wave H hm θ := by
    have hc : k H ≤ deg H := Nat.le_mul_of_pos_left _ (by omega)
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    rw [wave, Nat.cast_sub hc, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simp only [unit_bracket, Finset.prod_mul_distrib, ← Complex.ofReal_prod, unit_sum] at hz
  rw [mul_pow, hz, mul_pow, mul_pow, ← Complex.ofReal_pow ‖z‖ N, hn,
    Complex.ofReal_pow, unit_pow, unit_pow, unit_pow, unit_pow,
    mul_left_comm, unit_add, mul_comm (N:ℝ) ((deg H:ℝ)*θ), hh]

end Lee.Phase

import Lee.PhasePolySum

/-!
The torus sign test comes from a polynomial in the spectral variable z over
the coefficient ring ℂ[t]. On `(a,b) = (t,1)/L` each specialization agrees
with the real part on the circle, up to the factor `2*(2*L)^n`.
The signed parameter L allows both halves of the circle.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Lee.Phase
open Polynomial
open scoped ComplexConjugate

variable {n : ℕ} {G : Coeff n}

private def uPoly : Polynomial ℂ := 2 * (X + C Complex.I)
private def vPoly : Polynomial ℂ := 2 * (X - C Complex.I)

private theorem scaled_eval (hg : G.IsHermitian) (t : ℝ) (x : ℂ)
    (hx : x ≠ 0) (h : uPoly.eval (t:ℂ) * vPoly.eval (t:ℂ) = x * conj x) :
    ((pencilPoly uPoly vPoly G).map (evalRingHom (t:ℂ))).eval (x + conj x) =
    ((2 * (x^n * torus G (uPoly.eval (t:ℂ) / x) (vPoly.eval (t:ℂ) / x)).re : ℝ) : ℂ) := by
  have hy : conj x ≠ 0 := by simpa using hx
  have hu : conj (uPoly.eval (t:ℂ)) = vPoly.eval (t:ℂ) := by
    simp [uPoly, vPoly, sub_eq_add_neg, map_ofNat]
  have hv : conj (vPoly.eval (t:ℂ)) = uPoly.eval (t:ℂ) := by rw [← hu, starRingEnd_self_apply]
  rw [pencilPoly_eval _ _ _ _ _ _ hx hy h, ← Complex.add_conj,
    _root_.map_mul, _root_.map_pow, torus_conjugate hg, map_div₀, map_div₀, hu, hv]

private theorem eval_coordinates {t a b L : ℝ} (ha : L*a=t) (hb : L*b=1) :
    uPoly.eval (t:ℂ) = ((2*L:ℝ):ℂ) * (a + b*Complex.I) ∧
    vPoly.eval (t:ℂ) = ((2*L:ℝ):ℂ) * (a - b*Complex.I) := by
  have hc : (L:ℂ) * a = t := by exact_mod_cast ha
  have hd : (L:ℂ) * b = 1 := by exact_mod_cast hb
  simp only [uPoly,vPoly,eval_mul,eval_ofNat,eval_add,eval_sub,eval_X,eval_C,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  constructor
  · rw [mul_assoc, mul_add (L:ℂ), hc, ← mul_assoc, hd, one_mul]
  · rw [mul_assoc, mul_sub (L:ℂ), hc, ← mul_assoc, hd, one_mul]

private theorem quadratic_product (L a b θ : ℝ) (hab : a^2+b^2=1) :
    (((2*L:ℝ):ℂ) * (a+b*Complex.I)) * (((2*L:ℝ):ℂ) * (a-b*Complex.I)) =
      (((2*L:ℝ):ℂ) * q θ) * conj (((2*L:ℝ):ℂ) * q θ) := by
  have hq : q θ * conj (q θ) = 1 := by
    rw [Complex.mul_conj', show ‖q θ‖ = 1 from Complex.norm_exp_ofReal_mul_I θ]
    norm_num
  have hr : ((a:ℂ)+b*Complex.I)*((a:ℂ)-b*Complex.I) = 1 := by
    rw [← sq_sub_sq, mul_pow, Complex.I_sq, mul_neg_one, sub_neg_eq_add]
    exact_mod_cast hab
  rw [_root_.map_mul, Complex.conj_ofReal, mul_mul_mul_comm, hr,
    mul_mul_mul_comm (((2*L:ℝ):ℂ)) (q θ), hq]

private theorem quadratic_sum (L θ : ℝ) :
    ((4*L*Real.cos θ : ℝ):ℂ) =
    ((2*L:ℝ):ℂ) * q θ + conj (((2*L:ℝ):ℂ) * q θ) := by
  rw [Complex.add_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    show (q θ).re = Real.cos θ from Complex.exp_ofReal_mul_I_re θ]
  congr 1
  ring

/-- Conversion of the Hermitian torus polynomial into a two-variable polynomial.
The coefficient of z^n is independent of the direction parameter. -/
theorem polynomial (hg : G.IsHermitian) :
    ∃ P : Polynomial (Polynomial ℂ), P.natDegree ≤ n ∧
      (∃ c : ℂ, P.coeff n = Polynomial.C c) ∧
      ∀ t a b L θ : ℝ, a^2+b^2=1 → L*a=t → L*b=1 →
        (P.map (Polynomial.evalRingHom (t:ℂ))).eval ((4*L*Real.cos θ : ℝ) : ℂ) =
        ((2*(2*L)^n*circle G a b θ : ℝ) : ℂ) := by
  refine ⟨pencilPoly uPoly vPoly G, pencilPoly_degree _ _ _, pencilPoly_top _ _ _, ?_⟩
  intro t a b L θ hab ha hb
  have hl : L ≠ 0 := by intro h; simp [h] at hb
  have hs : ((2*L:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hx := mul_ne_zero hs (show q θ ≠ 0 from Complex.exp_ne_zero _)
  obtain ⟨hu,hv⟩ := eval_coordinates ha hb
  have he := quadratic_product L a b θ hab
  rw [← hu, ← hv] at he
  rw [quadratic_sum, scaled_eval hg t _ hx he, hu, hv,
    mul_div_mul_left _ _ hs, mul_div_mul_left _ _ hs, mul_pow, mul_assoc,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← mul_assoc]
  rfl

end Lee.Phase

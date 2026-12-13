import Lee.PhasePolyRec

/-! Conversion of one torus monomial to a polynomial in the spectral variable.
When the total exponent exceeds n, the excess is cancelled by the product
of the two quadratic roots. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Polynomial

abbrev Bi := Polynomial (Polynomial ℂ)

private theorem plain_shape (U V : Polynomial ℂ) (g : ℂ)
    {a b m n : ℕ} (h : a+b+m=n) :
    let P : Bi := C (C g * U^a * V^b) * rootSum (U*V) m
    P.natDegree ≤ n ∧ ∃ c : ℂ, P.coeff n = C c := by
  dsimp only
  constructor
  · exact (natDegree_C_mul_le _ _).trans ((rootSum_degree _ _).trans (by omega))
  · rw [coeff_C_mul]
    by_cases hm : m = n
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      rw [ha, hb, hm, rootSum_top]
      by_cases hn : n = 0
      · refine ⟨g * 2, ?_⟩
        simp [hn, show (2 : ℂ) = 1+1 from by norm_num]
        left; norm_num
      · exact ⟨g, by simp [hn]⟩
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt
        ((rootSum_degree _ _).trans_lt (by omega)), mul_zero, map_zero]⟩

def pencilTerm (U V : Polynomial ℂ) (g : ℂ) (n c d : ℕ) : Bi :=
  if c + d ≤ n then
    C (C g * U^c * V^d) * rootSum (U*V) (n-(c+d))
  else
    C (C g * U^(n-d) * V^(n-c)) * rootSum (U*V) (c+d-n)

theorem term_shape (U V : Polynomial ℂ) (g : ℂ)
    {n c d : ℕ} (hc : c ≤ n) (hd : d ≤ n) :
    (pencilTerm U V g n c d).natDegree ≤ n ∧
    ∃ k : ℂ, (pencilTerm U V g n c d).coeff n = C k := by
  unfold pencilTerm
  split
  · exact plain_shape U V g (by omega)
  · exact plain_shape U V g (by omega)

private theorem low {n c d : ℕ} {u v x : ℂ} (hx : x ≠ 0) (h : c+d ≤ n) :
    x ^ n * (u/x)^c * (v/x)^d = u^c * v^d * x^(n-(c+d)) := by
  rw [div_pow, div_pow]
  calc
    _ = x^n * (u^c * v^d) / x^(c+d) := by rw [pow_add]; ring
    _ = _ := by
      rw [div_eq_iff (pow_ne_zero _ hx), mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]

private theorem high {n c d : ℕ} {u v x y : ℂ}
    (hx : x ≠ 0) (huv : u * v = x * y) (hc : c ≤ n) (hd : d ≤ n) (h : ¬ c+d ≤ n) :
    x ^ n * (u/x)^c * (v/x)^d = u^(n-d) * v^(n-c) * y^(c+d-n) := by
  have he : u^c * v^d = u^(n-d)*v^(n-c)*(x*y)^(c+d-n) := by
    rw [← huv, mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add,
      show n-d+(c+d-n) = c by omega, show n-c+(c+d-n) = d by omega]
  rw [div_pow, div_pow]
  calc
    _ = x^n * (u^c * v^d) / x^(c+d) := by rw [pow_add]; ring
    _ = _ := by
      rw [div_eq_iff (pow_ne_zero _ hx), he, mul_pow]
      conv_rhs => arg 2; rw [← Nat.add_sub_of_le (show n ≤ c+d by omega), pow_add]
      ring

theorem term_eval (U V : Polynomial ℂ) (g t x y : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (huv : U.eval t * V.eval t = x * y)
    {n c d : ℕ} (hc : c ≤ n) (hd : d ≤ n) :
    ((pencilTerm U V g n c d).map (evalRingHom t)).eval (x+y) =
      x^n * (g * (U.eval t / x)^c * (V.eval t / x)^d) +
      y^n * (g * (U.eval t / y)^c * (V.eval t / y)^d) := by
  have he : (evalRingHom t) (U*V) = x*y := by
    rw [coe_evalRingHom, eval_mul, huv]
  have h₁ : ∀ a b m : ℕ,
      ((C (C g * U^a * V^b) * rootSum (U*V) m).map (evalRingHom t)).eval (x+y) =
      g * U.eval t ^ a * V.eval t ^ b * (x^m+y^m) := by
    intro a b m
    rw [Polynomial.map_mul, map_C, eval_mul, eval_C, coe_evalRingHom, eval_mul,
      eval_mul, eval_C, eval_pow, eval_pow, rootSum_eval _ _ x y he]
  have h₂ (z : ℂ) :
      z^n * (g * (U.eval t / z)^c * (V.eval t / z)^d) =
      g * (z^n * (U.eval t / z)^c * (V.eval t / z)^d) := by ring
  rw [h₂, h₂ y]
  unfold pencilTerm
  split
  next h => rw [h₁, low hx h, low hy h]; ring
  next h => rw [h₁, high hx huv hc hd h, high hy (huv.trans (mul_comm x y)) hc hd h]; ring

end Lee.Phase

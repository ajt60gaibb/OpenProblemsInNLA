import Lee.PhasePolyTerm

/-! Summing the converted monomials produces the spectral polynomial. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Polynomial
open scoped ComplexConjugate

variable {n : ℕ}

def pencilPoly (U V : Polynomial ℂ) (G : Coeff n) : Bi :=
  ∑ c, ∑ d, pencilTerm U V (G c d) n (c:ℕ) (d:ℕ)

theorem pencilPoly_degree (U V : Polynomial ℂ) (G : Coeff n) :
    (pencilPoly U V G).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun c _ =>
    natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
  exact (term_shape U V (G c d) (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)).1

theorem pencilPoly_top (U V : Polynomial ℂ) (G : Coeff n) :
    ∃ k : ℂ, (pencilPoly U V G).coeff n = C k := by
  choose L hL using fun c d : Fin (n+1) =>
    (term_shape U V (G c d) (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)).2
  exact ⟨∑ c, ∑ d, L c d, by simp only [pencilPoly, finsetSum_coeff, hL, _root_.map_sum]⟩

theorem pencilPoly_eval (U V : Polynomial ℂ) (G : Coeff n)
    (t x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (huv : U.eval t * V.eval t = x * y) :
    ((pencilPoly U V G).map (evalRingHom t)).eval (x+y) =
      x^n * torus G (U.eval t / x) (V.eval t / x) +
      y^n * torus G (U.eval t / y) (V.eval t / y) := by
  have he (c d : Fin (n+1)) :=
    term_eval U V (G c d) t x y hx hy huv (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
  simp only [pencilPoly, Polynomial.map_sum, eval_finsetSum, he,
    Finset.sum_add_distrib, torus, Finset.mul_sum]

theorem torus_conjugate {G : Coeff n} (hg : G.IsHermitian) (x y : ℂ) :
    conj (torus G x y) = torus G (conj y) (conj x) := by
  have hh (c d : Fin (n+1)) : conj (G d c) = G c d := congrArg (fun M => M c d) hg.eq
  simp only [torus, _root_.map_sum, _root_.map_mul, _root_.map_pow, hh]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

end Lee.Phase

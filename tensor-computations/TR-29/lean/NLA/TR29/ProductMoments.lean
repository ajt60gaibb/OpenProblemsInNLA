import NLA.TR29.Moments

/-! The affine moment rule evaluated on products of degree-bounded univariate polynomials. -/

noncomputable section

namespace NLA.TR29

open Polynomial

/-- In each block the affine W functional keeps only the constant and linear coefficients. -/
def coordinateFunctional (d : ℕ) (γ : ℂ) (p : ℂ[X]) : ℂ :=
  p.coeff 0 * ((d : ℂ) * γ) + p.coeff 1

private theorem eval_as_sum (p : ℂ[X]) (d : ℕ) (hp : p.natDegree ≤ d) (z : ℂ) :
    p.eval z = ∑ j : Fin (d+1), p.coeff j * z ^ (j : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => p.coeff j * z ^ j)]
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp) z

private theorem sum_coordinate (d : ℕ) (hd : 0 < d) (γ : ℂ) (p : ℂ[X]) :
    (∑ j : Fin (d+1), p.coeff j *
      (if (j : ℕ) = 0 then (d : ℂ) * γ else if (j : ℕ) = 1 then 1 else 0)) =
      coordinateFunctional d γ p := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => p.coeff j *
    (if j = 0 then (d : ℂ) * γ else if j = 1 then 1 else 0))]
  have h (j : ℕ) : p.coeff j *
        (if j = 0 then (d : ℂ) * γ else if j = 1 then 1 else 0) =
      (if j = 0 then p.coeff 0 * ((d : ℂ) * γ) else 0) +
      (if j = 1 then p.coeff 1 else 0) := by
    by_cases h0 : j = 0
    · simp [h0]
    by_cases h1 : j = 1 <;> simp [h0, h1]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [coordinateFunctional, hd]

/-- The weighted sum factors along the coordinates for any product in the full degree box. -/
theorem product_moments {k r : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {γ : Fin k → ℂ} {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (h : MomentRule d γ w z)
    (p : Fin k → ℂ[X]) (hp : ∀ i, (p i).natDegree ≤ d i) :
    (∑ l, w l * ∏ i, (p i).eval (z l i)) = ∏ i, coordinateFunctional (d i) (γ i) (p i) := by
  classical
  have expand (l : Fin r) : (∏ i, (p i).eval (z l i)) =
      ∑ a : (i : Fin k) → Fin (d i + 1), (∏ i, (p i).coeff (a i)) * (∏ i, z l i ^ (a i : ℕ)) := by
    simp_rw [eval_as_sum _ _ (hp _), Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (w _), ← Finset.mul_sum, h _ (fun i => Nat.le_of_lt_succ (Fin.isLt _)),
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin (d i + 1)) => (p i).coeff j *
      (if (j : ℕ) = 0 then (d i : ℂ) * γ i else if (j : ℕ) = 1 then 1 else 0))]
  exact Finset.prod_congr rfl (fun i _ => sum_coordinate (d i) (hd i) (γ i) (p i))

end NLA.TR29

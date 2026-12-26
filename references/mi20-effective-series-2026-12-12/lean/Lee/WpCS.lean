import Lee.WtDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Positivity of the logarithmic curvature matrix by Cauchy–Schwarz. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

private def pair (f g : ι → ℂ) : ℂ := ∑ k, f k * conj (g k)

private theorem pair_self (f : ι → ℂ) :
    pair f f = ((∑ k, ‖f k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [pair, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

private theorem pair_swap (f g : ι → ℂ) : pair f g = conj (pair g f) := by
  simp only [pair, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

private theorem pair_sum_left (g : Bool → ι → ℂ) (v : Bool → ℂ) (f : ι → ℂ) :
    pair (fun k => ∑ i, v i * g i k) f = ∑ i, v i * pair (g i) f := by
  simp only [pair, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem pair_sum_right (g : Bool → ι → ℂ) (v : Bool → ℂ) (f : ι → ℂ) :
    pair f (fun k => ∑ i, v i * g i k) = ∑ i, conj (v i) * pair f (g i) := by
  rw [pair_swap, pair_sum_left, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, ← pair_swap]

private theorem pair_cs (f g : ι → ℂ) :
    ‖pair g f‖ ^ 2 ≤ (∑ i, ‖g i‖ ^ 2) * ∑ i, ‖f i‖ ^ 2 := by
  have hn : ‖pair g f‖ ≤ ∑ i, ‖g i‖ * ‖f i‖ := by
    simpa only [pair, norm_mul, Complex.norm_conj] using
      norm_sum_le Finset.univ (fun i => g i * conj (f i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖g i‖) (fun i => ‖f i‖))

private theorem contract (f : ι → ℂ) (g : Bool → ι → ℂ) (v : Bool → ℂ) (s : ℂ) :
    (∑ i, ∑ j, ((pair (g i) (g j) * s - pair (g i) f * pair f (g j)) /
      s^2) * v i * conj (v j)) =
      let h := fun k => ∑ i, v i * g i k
      (pair h h * s - pair h f * pair f h) / s^2 := by
  simp only [pair_sum_left, pair_sum_right, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem curvature_cs (f : ι → ℂ) (g : Bool → ι → ℂ) (v : Bool → ℂ)
    (hp : 0 < ∑ k, ‖f k‖^2) :
    0 ≤ (∑ i, ∑ j, (((∑ k, g i k * conj (g j k)) * ((∑ k, ‖f k‖^2 : ℝ) : ℂ) -
      (∑ k, g i k * conj (f k)) * (∑ k, f k * conj (g j k))) /
        ((∑ k, ‖f k‖^2 : ℝ) : ℂ)^2) * v i * conj (v j)).re := by
  let h := fun k => ∑ i, v i * g i k
  refine le_trans (b := ((pair h h * ((∑ k, ‖f k‖^2 : ℝ) : ℂ) - pair h f * pair f h) /
    ((∑ k, ‖f k‖^2 : ℝ) : ℂ)^2).re) ?_ (le_of_eq (congrArg Complex.re
      (contract f g v _).symm))
  rw [pair_self, pair_swap f h, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_re]
  exact div_nonneg (sub_nonneg.mpr (pair_cs f h)) (sq_pos_of_pos hp).le

end Lee.Phase.Wt

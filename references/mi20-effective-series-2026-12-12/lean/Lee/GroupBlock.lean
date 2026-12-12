import Lee.Model
import Mathlib.Data.Matrix.Basis

/-!
Realizing a balanced group of eigenvalues with zero diagonal.
A constant off-diagonal matrix gives a rank-one perturbation of a scalar matrix.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Neutral Polynomial
open scoped Matrix ComplexOrder MatrixOrder
variable {m : ℕ}

private def groupMatrix (m : ℕ) (a : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  vecMulVec (fun _ => (a:ℂ)) (fun _ => 1) - Matrix.scalar (Fin m) (a:ℂ)

private theorem group_charpoly (hm : 2 ≤ m) (a : ℝ) :
    (groupMatrix m a).charpoly =
      (X - C (((m:ℂ)-1) * (a:ℂ))) * (X + C (a:ℂ))^(m-1) := by
  have he : (vecMulVec (fun _ : Fin m => (a:ℂ)) (fun _ : Fin m => (1:ℂ))).charpoly =
      (X - C ((m:ℂ)*(a:ℂ))) * X^(m-1) := by
    rw [Matrix.charpoly_vecMulVec]
    simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Polynomial.smul_eq_C_mul, sub_mul, ← pow_succ']
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [groupMatrix, Matrix.charpoly_sub_scalar, he, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  simp only [map_mul, map_sub, map_one]
  ring

theorem group_block (hm : 2 ≤ m) {x : ℝ} (_hx : 0 < x) :
    ∃ Q : Matrix (Fin m) (Fin m) ℂ, Q.IsHermitian ∧ IsNeutral m Q ∧
      spec Q = {x} + (m-1) • ({-(x/((m-1:ℕ):ℝ))} : Multiset ℝ) := by
  let a := x / ((m-1:ℕ):ℝ)
  let E (i : Fin m) : Matrix (Fin m) (Fin m) ℂ := Matrix.single i i 1
  refine ⟨groupMatrix m a, ?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    ext j k
    by_cases hj : j = k
    · subst k
      simp [groupMatrix, vecMulVec_apply]
    · simp [groupMatrix, vecMulVec_apply, hj, Ne.symm hj]
  · refine ⟨E, fun i => ?_, fun i j => ?_, Matrix.sum_single_one, fun i => ?_⟩
    · simp [Matrix.IsHermitian, E]
    · by_cases hi : i = j
      · subst j
        simp [E]
      · simp [E, hi]
    · have hq : groupMatrix m a i i = 0 := by simp [groupMatrix, vecMulVec_apply]
      simp [E, Matrix.single_mul_mul_single, hq]
  · have hc : ((m : ℂ)-1) * (a:ℂ) = (x:ℂ) := by
      have ha : ((m-1:ℕ):ℝ) * a = x :=
        mul_div_cancel₀ _ (by exact_mod_cast (show m-1 ≠ 0 by omega))
      have ht := congrArg Complex.ofReal ha
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_one] using ht
    have hh := group_charpoly hm a
    rw [hc] at hh
    have hn := (Matrix.charpoly_monic (groupMatrix m a)).ne_zero
    rw [hh] at hn
    rw [spec, hh, Polynomial.roots_mul hn, Polynomial.roots_X_sub_C, Polynomial.roots_pow,
      Polynomial.roots_X_add_C, Multiset.map_add, Multiset.nsmul_singleton, Multiset.map_replicate]
    simp [a, Multiset.nsmul_singleton]

end Lee.Pair

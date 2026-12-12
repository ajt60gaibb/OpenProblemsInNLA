import Lee.BlockDet
import Lee.Basic

/-!
The Gram matrices of two rectangular rows preserve both objective traces
in the reduction to positive pairs. The argument includes rank-deficient
rows and permits different row and column dimensions.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Neutral

open NLA.MI20 Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ} {p : ℝ}

/-- The extra zero eigenvalues of either rectangular product contribute nothing. -/
theorem spectralSum_mul_comm (f : ℝ → ℝ) (hf : f 0 = 0)
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    spectralSum f (A * B) = spectralSum f (B * A) := by
  have hr := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' A B)
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hr
  have hw := congrArg (Multiset.map fun z : ℂ => f z.re) hr
  have hs := congrArg Multiset.sum hw
  simp only [Multiset.map_add, Multiset.nsmul_singleton, Multiset.map_replicate,
    Complex.zero_re, hf, Multiset.sum_add, Multiset.sum_replicate, smul_zero, zero_add] at hs
  exact hs

/-- The sandwich trace of the two Gram matrices equals the Schatten power
of the cross product of the original rows. -/
theorem row_fidelity (hp : 0 < p) (V W : Matrix (Fin n) ι ℂ) :
    fidelityPower p (Vᴴ * V) (Wᴴ * W) = schattenNorm p (V * Wᴴ) ^ p := by
  rw [schattenNorm_rpow_eq _ hp, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, Matrix.mul_assoc W Vᴴ V]
  have hs := spectralSum_mul_comm (fun x => x ^ (p / 2))
    (Real.zero_rpow (half_pos hp).ne') W (Vᴴ * V * Wᴴ)
  rw [← Matrix.mul_assoc W, Matrix.mul_assoc (Vᴴ * V)] at hs
  rw [hs, fidelityPower]
  unfold spectralSum
  rw [sandwich_charpoly _ (posSemidef_conjTranspose_mul_self W)]

/-- The denominator of the pair problem equals the Schatten power of the
positive product of the row and its adjoint. -/
theorem row_den (hp : 0 < p) (W : Matrix (Fin n) ι ℂ) :
    spectralSum (fun x => x ^ p) (Wᴴ * W) = schattenNorm p (W * Wᴴ) ^ p := by
  have hw := posSemidef_self_mul_conjTranspose W
  have hn : 0 ≤ ∑ i, hw.isHermitian.eigenvalues i ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw.eigenvalues_nonneg i) _
  rw [spectralSum_mul_comm (fun x => x ^ p) (Real.zero_rpow hp.ne') Wᴴ W, spectralSum_eq _ hw.isHermitian,
    Internal.schattenNorm_posSemidef hw, one_div, Real.rpow_inv_rpow hn hp.ne']

end Lee.Neutral

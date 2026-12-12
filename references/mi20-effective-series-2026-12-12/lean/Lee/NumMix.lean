import Lee.PieceBasic
import Lee.Triangle
import Lee.Attained
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
Symmetric scaling of two orthogonal subspaces controls the numerator
by the Schatten triangle inequality and scalar convexity.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Taper
open NLA.MI20 Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : ℕ} {p a b : ℝ} {X Y P : Matrix (Fin n) (Fin n) ℂ}

private theorem gram_piece (hx : X.PosSemidef) (hP : P.IsHermitian) (a b : ℝ) :
    (CFC.sqrt X * cut P a b)ᴴ * (CFC.sqrt X * cut P a b) = piece P a b X := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  rw [Matrix.conjTranspose_mul, (cut_herm hP a b).eq, hh.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt X), CFC.sqrt_mul_sqrt_self X hx.nonneg,
    ← Matrix.mul_assoc]
  rfl

private theorem piece_norm (hp : 0 < p) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hP : P.IsHermitian) (hP2 : P*P=P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fidelityPower p (piece P a b X) (piece P a b Y) =
      schattenNorm p (CFC.sqrt X * mix P a b * CFC.sqrt Y) ^ p := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  rw [← gram_piece hx hP a b, ← gram_piece hy hP a b, Neutral.row_fidelity hp,
    Matrix.conjTranspose_mul, (cut_herm hP a b).eq, hh.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cut P a b), cut_sq hP2 ha hb, ← Matrix.mul_assoc]

private theorem mean_bound (hp : 1 < p) {x y z c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hc : 0 ≤ c) (h : c*z ≤ x+y) :
    2 * (c/2)^p * z^p ≤ x^p + y^p := by
  have hmid := (convexOn_rpow hp.le).2 (show x ∈ Set.Ici (0:ℝ) from hx)
    (show y ∈ Set.Ici (0:ℝ) from hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hl : (c/2*z)^p ≤ (1/2*x + 1/2*y)^p :=
    Real.rpow_le_rpow (by positivity) (by linarith) (zero_lt_one.trans hp).le
  rw [Real.mul_rpow (by positivity) hz] at hl
  linarith

theorem num_mix (hp : 1 < p) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hP : P.IsHermitian) (hP2 : P*P=P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * ((a+b)/2)^p * fidelityPower p X Y ≤
      fidelityPower p (piece P a b X) (piece P a b Y) +
      fidelityPower p (piece P b a X) (piece P b a Y) := by
  have hp0 := zero_lt_one.trans hp
  have hX := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hY := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have h := Neutral.row_fidelity hp0 (CFC.sqrt X) (CFC.sqrt Y)
  rw [hX.eq, hY.eq, CFC.sqrt_mul_sqrt_self X hx.nonneg, CFC.sqrt_mul_sqrt_self Y hy.nonneg] at h
  rw [piece_norm hp0 hx hy hP hP2 ha hb, piece_norm hp0 hx hy hP hP2 hb ha, h]
  apply mean_bound hp (Internal.schattenNorm_nonneg _ _) (Internal.schattenNorm_nonneg _ _)
    (Internal.schattenNorm_nonneg _ _) (add_nonneg ha hb)
  refine le_trans ?_ (schatten_triangle hp _ _)
  rw [← Matrix.add_mul, ← Matrix.mul_add, mix_swap, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, schattenNorm_smul_nonneg hp0 (add_nonneg ha hb)]

end Lee.Taper

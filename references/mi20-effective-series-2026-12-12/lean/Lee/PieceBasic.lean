import Lee.TaperDefs

/-! Identities for rescaling two complementary orthogonal subspaces. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Taper
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : ℕ} {a b : ℝ} {Y P : Matrix (Fin n) (Fin n) ℂ}

theorem cut_herm (hP : P.IsHermitian) (a b : ℝ) : (cut P a b).IsHermitian := by
  simp only [IsHermitian, cut, mix, conjTranspose_add, conjTranspose_smul, star_trivial,
    hP.eq, conjTranspose_sub, conjTranspose_one]

theorem cut_sq (hP2 : P*P=P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cut P a b * cut P a b = mix P a b := by
  have hp : P * (1-P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
  have hq : (1-P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP2, sub_self]
  have hq2 : (1-P) * (1-P) = 1-P := by rw [Matrix.mul_sub, Matrix.mul_one, hq, sub_zero]
  simp only [cut, mix, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hP2, hp, hq, hq2, smul_zero, zero_add, add_zero, smul_smul,
    Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

theorem piece_psd (hy : Y.PosSemidef) (hP : P.IsHermitian) (a b : ℝ) :
    (piece P a b Y).PosSemidef := by
  simpa only [piece, (cut_herm hP a b).eq] using hy.mul_mul_conjTranspose_same (cut P a b)

theorem mix_swap (P : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :
    mix P a b + mix P b a = (a+b) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  simp only [mix, smul_sub, add_smul]
  abel

end Lee.Taper

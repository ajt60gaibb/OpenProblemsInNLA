import Solution

/-!
The Hilbert–Schmidt modulus bound by the paired polar trace inequality.
This gives a quantitative rounding estimate even for singular matrices.
-/

set_option autoImplicit false
namespace Lee
open NLA.MI20 Matrix
open scoped Matrix ComplexOrder

variable {n : ℕ}

private theorem hs_diff_sq (A B : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (A - B) ^ 2 =
      schattenNorm 2 A ^ 2 - (trace (Bᴴ * A)).re -
        ((trace (Aᴴ * B)).re - schattenNorm 2 B ^ 2) := by
  simp only [schattenNorm_two_sq, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, Complex.sub_re]

private theorem hs_trace (A B : Matrix (Fin n) (Fin n) ℂ) :
    2 * (trace (Aᴴ * B)).re ≤ schattenNorm 2 A * schattenNorm 2 B +
      (trace (matrixAbs A * matrixAbs B)).re := by
  obtain ⟨ht, h⟩ := Internal.norm_trace_conjTranspose_mul_le_sqrt A B
  rw [Internal.schattenNorm_two_matrixAbs, Internal.schattenNorm_two_matrixAbs] at h
  have ha := mul_nonneg (Internal.schattenNorm_nonneg 2 A) (Internal.schattenNorm_nonneg 2 B)
  have he := sq_nonneg (Real.sqrt (schattenNorm 2 A * schattenNorm 2 B) -
    Real.sqrt (trace (matrixAbs A * matrixAbs B)).re)
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt ht, (Complex.re_le_norm _).trans h]

/-- The squared estimate retains the sharp Hilbert–Schmidt factor. -/
theorem abs_diff_hs_sq (A B : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (matrixAbs A - matrixAbs B) ^ 2 ≤ 2 * schattenNorm 2 (A - B) ^ 2 := by
  rw [hs_diff_sq, hs_diff_sq, Internal.schattenNorm_two_matrixAbs,
    Internal.schattenNorm_two_matrixAbs, (Internal.matrixAbs_isHermitian A).eq,
    (Internal.matrixAbs_isHermitian B).eq]
  nlinarith [hs_trace A B, hs_trace B A, sq_nonneg (schattenNorm 2 A - schattenNorm 2 B)]

theorem abs_diff_hs (A B : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (matrixAbs A - matrixAbs B) ≤ 2 * schattenNorm 2 (A - B) := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Internal.schattenNorm_nonneg 2 _))
  nlinarith [abs_diff_hs_sq A B, sq_nonneg (schattenNorm 2 (A - B))]

end Lee

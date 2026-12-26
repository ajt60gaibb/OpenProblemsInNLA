import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! The entrywise sign transform and the Hermitian parts of a complex matrix. -/

open Matrix
open scoped Matrix

namespace NLA.Proofs.SP13

variable {ι : Type*} [LinearOrder ι]

/-- The Hermitian conjugate defined by the order of the matrix indices. -/
def triangularConjugate (B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if i < j then -Complex.I * B i j else if j < i then Complex.I * B i j else 0

@[simp] theorem triangularConjugate_apply_diag (B : Matrix ι ι ℂ) (i : ι) :
    triangularConjugate B i i = 0 := by simp [triangularConjugate]

theorem isHermitian_triangularConjugate {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (triangularConjugate B).IsHermitian := by
  ext i j
  have hij : star (B j i) = B i j := congrFun (congrFun hB i) j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [triangularConjugate, h, not_lt_of_gt h, hij]
  · simp [triangularConjugate]
  · simp [triangularConjugate, h, not_lt_of_gt h, hij]

theorem triangularConjugate_upper (B : Matrix ι ι ℂ) :
    (B + Complex.I • triangularConjugate B).IsUpperTriangular := by
  intro i j h
  change j < i at h
  simp [triangularConjugate, h, not_lt_of_gt h, ← mul_assoc Complex.I Complex.I,
    Complex.I_mul_I]

theorem triangularConjugate_sub (B C : Matrix ι ι ℂ) :
    triangularConjugate (B - C) = triangularConjugate B - triangularConjugate C := by
  ext i j
  simp only [triangularConjugate, Matrix.sub_apply]
  split_ifs <;> ring

/-- The matrix with the same real part of each diagonal entry and zero off-diagonal entries. -/
def realDiagonal (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => ((A i i).re : ℂ)

/-- The usual real Hermitian part, (A+Aᴴ)/2. -/
noncomputable def hermitianRealPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)

/-- The imaginary Hermitian part, (A−Aᴴ)/(2i). -/
noncomputable def hermitianImagPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-(((1 / 2 : ℝ) : ℂ))) • (Complex.I • (A - Aᴴ))

@[simp] theorem isHermitian_realDiagonal (A : Matrix ι ι ℂ) :
    (realDiagonal A).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [realDiagonal]
  · simp [realDiagonal, h, Ne.symm h]

omit [LinearOrder ι] in
@[simp] theorem isHermitian_hermitianRealPart (A : Matrix ι ι ℂ) :
    (hermitianRealPart A).IsHermitian := by
  unfold Matrix.IsHermitian hermitianRealPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, add_comm]

omit [LinearOrder ι] in
@[simp] theorem isHermitian_hermitianImagPart (A : Matrix ι ι ℂ) :
    (hermitianImagPart A).IsHermitian := by
  unfold Matrix.IsHermitian hermitianImagPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, map_neg, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  rw [neg_smul, ← neg_sub A Aᴴ, smul_neg, neg_neg]

private theorem twice_imag_mul_half (z : ℂ) :
    Complex.I * ((2 : ℂ)⁻¹ * (Complex.I * z)) = -(2 : ℂ)⁻¹ * z := by
  calc
    _ = (Complex.I * Complex.I) * ((2 : ℂ)⁻¹ * z) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- The real Hermitian part of a triangular matrix differs from the real
diagonal exactly by its imaginary part's sign transform. -/
theorem realDiagonal_eq_real_add_triangularConjugate {T : Matrix ι ι ℂ}
    (hT : T.IsUpperTriangular) :
    realDiagonal T = hermitianRealPart T + triangularConjugate (hermitianImagPart T) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hz := hT (i := j) (j := i) hij
    simp [realDiagonal, ne_of_lt hij, hermitianRealPart, hermitianImagPart,
      triangularConjugate, hij, hz, twice_imag_mul_half]
  · have h : (T i i + (starRingEnd ℂ) (T i i)) = (2 : ℂ) * ↑(T i i).re := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      ring
    simp [realDiagonal, hermitianRealPart]
    linear_combination -h / 2
  · have hz := hT (i := i) (j := j) hij
    simp [realDiagonal, ne_of_gt hij, hermitianRealPart, hermitianImagPart,
      triangularConjugate, hij, hz, not_lt_of_gt hij, twice_imag_mul_half]

#print axioms triangularConjugate_upper
#print axioms realDiagonal_eq_real_add_triangularConjugate

end NLA.Proofs.SP13

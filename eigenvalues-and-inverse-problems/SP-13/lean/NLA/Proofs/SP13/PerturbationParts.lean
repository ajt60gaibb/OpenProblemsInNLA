import NLA.Proofs.SP13.SchurBasis
import NLA.Proofs.SP13.TraceSplit
import NLA.Proofs.SP13.TriangularWeakType
import NLA.Proofs.SP13.SpectralComparison

/-! A finite trace-cost estimate for both parts of a perturbed Schur matrix. -/

open Matrix
open scoped BigOperators ComplexOrder Matrix

namespace NLA.Proofs.SP13

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Euc" => EuclideanSpace ℂ (Fin n)

theorem hermitianRealPart_add (A B : Mat) :
    hermitianRealPart (A + B) = hermitianRealPart A + hermitianRealPart B := by
  unfold hermitianRealPart
  rw [Matrix.conjTranspose_add, ← smul_add]
  congr 1
  abel

theorem hermitianImagPart_add (A B : Mat) :
    hermitianImagPart (A + B) = hermitianImagPart A + hermitianImagPart B := by
  unfold hermitianImagPart
  rw [Matrix.conjTranspose_add, ← smul_add, ← smul_add]
  congr 2
  abel

theorem hermitianRealPart_of_isHermitian {A : Mat} (hA : A.IsHermitian) :
    hermitianRealPart A = A := by
  unfold hermitianRealPart
  rw [hA, ← two_smul ℂ A, smul_smul]
  norm_num

theorem hermitianImagPart_of_isHermitian {A : Mat} (hA : A.IsHermitian) :
    hermitianImagPart A = 0 := by
  simp [hermitianImagPart, hA.eq]

theorem hermitianImagPart_apply_diag (A : Mat) (i : Fin n) :
    hermitianImagPart A i i = (A i i).im := by
  simp only [hermitianImagPart, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    ring
  · simp [Complex.mul_re, Complex.mul_im]

theorem hermitianRealPart_conj (U A : Mat) :
    hermitianRealPart (Uᴴ * A * U) = Uᴴ * hermitianRealPart A * U := by
  unfold hermitianRealPart
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul]

theorem hermitianImagPart_conj (U A : Mat) :
    hermitianImagPart (Uᴴ * A * U) = Uᴴ * hermitianImagPart A * U := by
  unfold hermitianImagPart
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.sub_mul]

theorem trace_conj_unitary (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Mat) :
    (((U : Mat)ᴴ * A * U) : Mat).trace = A.trace := by
  have hu : (U : Mat) * (U : Mat)ᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]

/-- The real diagonal of a Schur form and the conjugated unperturbed
Hermitian matrix differ by the two trace-controlled Hermitian parts. -/
theorem schur_difference_and_imaginary_bound (U : Matrix.unitaryGroup (Fin n) ℂ) (H E : Mat)
    (hH : H.IsHermitian) {T : Mat} (hT : T = (U : Mat)ᴴ * (H + E) * U)
    (htri : T.IsUpperTriangular) :
    ∃ P Q R S : Mat, P.PosSemidef ∧ Q.PosSemidef ∧ R.PosSemidef ∧ S.PosSemidef ∧
      realDiagonal T - (U : Mat)ᴴ * H * U =
        P - Q + (triangularConjugate R - triangularConjugate S) ∧
      P.trace.re + Q.trace.re = NLA.Statements.SP13.NuclearNorm E ∧
      R.trace.re + S.trace.re = NLA.Statements.SP13.NuclearNorm E ∧
      (∑ i, |(T i i).im|) ≤ NLA.Statements.SP13.NuclearNorm E := by
  obtain ⟨P, Q, hP, hQ, hRe, hr⟩ := exists_psd_split_hermitianRealPart E
  obtain ⟨R, S, hR, hS, hIm, hi⟩ := exists_psd_split_hermitianImagPart E
  let V : Mat := U
  let C := fun A : Mat => Vᴴ * A * V
  have hc : ∀ A B : Mat, C (A - B) = C A - C B := by
    intro A B
    simp [C, Matrix.mul_sub, Matrix.sub_mul]
  have hp (A : Mat) (hA : A.PosSemidef) : (C A).PosSemidef :=
    hA.conjTranspose_mul_mul_same V
  have ht (A : Mat) : (C A).trace = A.trace := trace_conj_unitary U A
  have hTadd : T = C H + C E := by
    rw [hT]
    simp [C, V, Matrix.mul_add, Matrix.add_mul]
  have hCH : (C H).IsHermitian := by
    unfold C Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  have him : hermitianImagPart T = C R - C S := by
    rw [hTadd, hermitianImagPart_add, hermitianImagPart_of_isHermitian hCH, zero_add]
    change hermitianImagPart (Vᴴ * E * V) = _
    exact (hermitianImagPart_conj V E).trans (congrArg C hIm |>.trans (hc R S))
  have hre : hermitianRealPart T = C H + (C P - C Q) := by
    rw [hTadd, hermitianRealPart_add, hermitianRealPart_of_isHermitian hCH]
    congr 1
    exact (hermitianRealPart_conj V E).trans (congrArg C hRe |>.trans (hc P Q))
  refine ⟨C P, C Q, C R, C S, hp P hP, hp Q hQ, hp R hR, hp S hS, ?_, ?_, ?_, ?_⟩
  · rw [realDiagonal_eq_real_add_triangularConjugate htri, hre, him, triangularConjugate_sub]
    change C H + (C P - C Q) + (triangularConjugate (C R) - triangularConjugate (C S)) -
      C H = _
    abel
  · simpa only [ht] using hr
  · simpa only [ht] using hi
  · calc
      _ ≤ ∑ i, (((C R) i i).re + ((C S) i i).re) := by
        apply Finset.sum_le_sum
        intro i _
        have hdi := congrArg (fun A : Mat => (A i i).re) him
        simp only [hermitianImagPart_apply_diag, Complex.ofReal_re, Matrix.sub_apply,
          Complex.sub_re] at hdi
        rw [hdi, abs_le]
        have hri := (Complex.nonneg_iff.mp ((hp R hR).diag_nonneg (i := i))).1
        have hsi := (Complex.nonneg_iff.mp ((hp S hS).diag_nonneg (i := i))).1
        constructor <;> linarith
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum]
        change (C R).trace.re + (C S).trace.re = _
        simpa only [ht] using hi

#print axioms schur_difference_and_imaginary_bound

end NLA.Proofs.SP13

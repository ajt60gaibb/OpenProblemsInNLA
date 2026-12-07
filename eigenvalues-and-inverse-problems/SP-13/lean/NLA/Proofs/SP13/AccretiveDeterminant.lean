import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! A determinant bound for adding a positive semidefinite matrix to an
accretive matrix. This is a finite-dimensional step in the SP-13 proof. -/

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace NLA.Proofs.SP13

theorem det_one_add_smul_of_isHermitian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (c : ℂ) :
    (1 + c • P).det = ∏ i : ι, (1 + c * (hP.eigenvalues i : ℂ)) := by
  let U : Matrix.unitaryGroup ι ℂ := hP.eigenvectorUnitary
  let d : Matrix ι ι ℂ := diagonal (fun i => (hP.eigenvalues i : ℂ))
  have hPd : 1 + c • P = Unitary.conjStarAlgAut ℂ _ U (1 + c • d) := by
    rw [map_add, map_one, map_smul]
    exact congrArg (fun M : Matrix ι ι ℂ => 1 + c • M) hP.spectral_theorem
  have hdiag : 1 + c • d = diagonal (fun i => 1 + c * (hP.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [d, hij]
  have hUdet : (star (↑U : Matrix ι ι ℂ)).det * (↑U : Matrix ι ι ℂ).det = 1 := by
    rw [← Matrix.det_mul, Unitary.coe_star_mul_self, Matrix.det_one]
  rw [hPd, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  rw [mul_comm ((↑U : Matrix ι ι ℂ).det), mul_assoc, mul_comm (↑U : Matrix ι ι ℂ).det,
    hUdet, mul_one, hdiag, Matrix.det_diagonal]

private theorem one_le_norm_det_one_add_of_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P.PosSemidef) : 1 ≤ ‖(1 + P).det‖ := by
  rw [← one_smul ℂ P, det_one_add_smul_of_isHermitian hP.isHermitian, norm_prod]
  calc
    (1 : ℝ) = ∏ _ : ι, (1 : ℝ) := by simp
    _ ≤ ∏ i : ι, ‖1 + 1 * (hP.isHermitian.eigenvalues i : ℂ)‖ := by
      apply Finset.prod_le_prod (fun _ _ => zero_le_one)
      intro i _
      rw [one_mul]
      have hi := hP.eigenvalues_nonneg i
      have e : (1 : ℂ) + (hP.isHermitian.eigenvalues i : ℂ) =
          ((1 + hP.isHermitian.eigenvalues i : ℝ) : ℂ) := by simp
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith

/-- If the real Hermitian part of `C` is nonnegative, then each factor in
the determinant modulus of `I+C` contributes at least one in aggregate. -/
theorem one_le_norm_det_one_add_of_accretive
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ}
    (hC : (C + Cᴴ).PosSemidef) : 1 ≤ ‖(1 + C).det‖ := by
  have h := one_le_norm_det_one_add_of_posSemidef
    (hC.add (Matrix.posSemidef_conjTranspose_mul_self C))
  have hm : (1 + C)ᴴ * (1 + C) = 1 + (C + Cᴴ + Cᴴ * C) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [← hm, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star] at h
  nlinarith [norm_nonneg ((1 + C).det)]

/-- An invertible accretive matrix cannot decrease its determinant modulus
when a positive semidefinite matrix is added. -/
theorem norm_det_le_norm_det_add_of_accretive
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A P : Matrix ι ι ℂ}
    (hA : (A + Aᴴ).PosSemidef) (hdet : IsUnit A.det) (hP : P.PosSemidef) :
    ‖A.det‖ ≤ ‖(A + P).det‖ := by
  let V := CFC.sqrt P
  have hV : Vᴴ = V := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have hVP : Vᴴ * V = P := by
    rw [hV, ← pow_two, CFC.sq_sqrt P hP.nonneg]
  let B := A⁻¹
  have hAB : A * B = 1 := A.mul_nonsing_inv hdet
  have hBA : Bᴴ * Aᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hAB
  have hB : (B + Bᴴ).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same B
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hAB, Matrix.mul_one,
      ← Matrix.mul_assoc Bᴴ Aᴴ B, hBA, Matrix.one_mul, add_comm] using h
  have hVB : (V * B * Vᴴ + (V * B * Vᴴ)ᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using
      hB.mul_mul_conjTranspose_same V
  have h1 := one_le_norm_det_one_add_of_accretive hVB
  have heq : (A + P).det = A.det * (1 + V * B * Vᴴ).det := by
    have hf : A + P = A * (1 + (B * Vᴴ) * V) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc A (B * Vᴴ) V,
        ← Matrix.mul_assoc A B Vᴴ, hAB, Matrix.one_mul, hVP]
    rw [hf, Matrix.det_mul, Matrix.det_one_add_mul_comm (B * Vᴴ) V, Matrix.mul_assoc]
  rw [heq, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h1

#print axioms one_le_norm_det_one_add_of_accretive
#print axioms norm_det_le_norm_det_add_of_accretive
#print axioms det_one_add_smul_of_isHermitian

end NLA.Proofs.SP13

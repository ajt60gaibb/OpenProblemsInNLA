import Lee.HVStable

/-! The Hermitian similarity at a real parameter and the polynomial
numerator of the resulting Hermitian matrix. -/
set_option autoImplicit false
noncomputable section
namespace Lee.HV
open Matrix Polynomial
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

theorem conjugate_hermitian {J S M : Matrix (Fin n) (Fin n) ℂ} {g : ℂ}
    (hu : S.det ≠ 0) (hg : Sᴴ * S = g • M) (hj : M * J = Jᴴ * M) :
    (S * J * S⁻¹).IsHermitian := by
  have hs : IsUnit S.det := isUnit_iff_ne_zero.mpr hu
  have he : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hs
  have he' : Sᴴ * S⁻¹ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, he, Matrix.conjTranspose_one]
  apply (IsUnit.of_mul_eq_one _ he').mul_right_inj.mp
  apply ((S.isUnit_iff_isUnit_det.mpr hs).mul_left_inj.mp)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc Sᴴ, he', Matrix.one_mul,
    Matrix.mul_assoc _ Sᴴ, hg, Matrix.mul_smul, ← hj,
    Matrix.mul_assoc Sᴴ _ S, Matrix.nonsing_inv_mul_cancel_right _ _ hs,
    ← Matrix.mul_assoc, hg, Matrix.smul_mul]

def numerator (S J : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :=
  S * J * S.adjugate

theorem eval_numerator {S J : Matrix (Fin n) (Fin n) (Polynomial ℂ)}
    {t : ℝ} (hu : S.det.eval (t:ℂ) ≠ 0) :
    ev t (numerator S J) = S.det.eval (t:ℂ) • (ev t S * ev t J * (ev t S)⁻¹) := by
  rw [← ev_det] at hu ⊢
  have hh : ev t S.adjugate = (ev t S).adjugate :=
    (Polynomial.evalRingHom (t:ℂ)).map_adjugate S
  have hd := isUnit_iff_ne_zero.mpr hu
  unfold numerator
  rw [map_mul, map_mul, hh]
  apply ((ev t S).isUnit_iff_isUnit_det.mpr hd).mul_left_inj.mp
  rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hd]

theorem eval_quotient {S J K : Matrix (Fin n) (Fin n) (Polynomial ℂ)}
    {t : ℝ} (hu : S.det.eval (t:ℂ) ≠ 0) (hk : numerator S J = S.det • K) :
    ev t K = ev t S * ev t J * (ev t S)⁻¹ := by
  apply smul_right_injective _ hu
  change _ • ev t K = S.det.eval (t:ℂ) • (ev t S * ev t J * (ev t S)⁻¹)
  rw [← eval_numerator hu, hk]
  ext i j
  rw [ev_apply, Matrix.smul_apply, Matrix.smul_apply, ev_apply]
  exact (Polynomial.eval_mul).symm

theorem reflect_eq {S J M : Matrix (Fin n) (Fin n) (Polynomial ℂ)}
    {g : Polynomial ℂ} {t : ℝ} (hu : S.det.eval (t:ℂ) ≠ 0)
    (hg : (ev t S)ᴴ * ev t S = g.eval (t:ℂ) • ev t M)
    (hj : ev t M * ev t J = (ev t J)ᴴ * ev t M) :
    star (S.det.eval (t:ℂ)) • ev t (numerator S J) =
      S.det.eval (t:ℂ) • (ev t (numerator S J))ᴴ := by
  have hh := conjugate_hermitian (by rw [ev_det]; exact hu) hg hj
  rw [eval_numerator hu, Matrix.conjTranspose_smul, hh.eq, smul_comm]

end Lee.HV

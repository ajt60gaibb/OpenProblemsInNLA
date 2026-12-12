import Lee.BiDef

/-! Spectral factorization of the bidisk determinant along a complex line. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

private theorem det_affine {N : ℕ} {M : Mat N} (hm : M.IsHermitian) (x y : ℂ) :
    (x • 1 - y • M).det = ∏ i, (x - y * (hm.eigenvalues i : ℂ)) := by
  let U := Unitary.conjStarAlgAut ℂ _ hm.eigenvectorUnitary
  have hd (D : Mat N) : (U D).det = D.det := by
    unfold U
    rw [Unitary.conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  let D : Mat N := diagonal (RCLike.ofReal ∘ hm.eigenvalues)
  have he : x • 1 - y • M = U (x • 1 - y • D) := by
    rw [map_sub, map_smul, map_smul, map_one, ← show M = U D from hm.spectral_theorem]
  rw [he, hd]
  unfold D
  rw [smul_one_eq_diagonal, ← diagonal_smul, diagonal_sub, det_diagonal]
  rfl

private theorem affine_pair {N : ℕ} {A B : Mat N}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (a b : ℝ) (s r : ℂ) :
    (s * ((a + b * Complex.I) * r)) • tmat A B +
      (s * ((a - b * Complex.I) * r)) • (tmat A B)ᴴ =
      -(s * r / 2) • (a • A + b • B) := by
  apply Matrix.ext
  intro i j
  simp only [tmat, conjTranspose_smul, conjTranspose_sub, ha.eq, hb.eq, Complex.star_def,
    map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  linear_combination (s * r * (b : ℂ) * B i j / 2) * Complex.I_sq

/-- Radial and angular substitutions can both be made through the multiplier r. -/
theorem bidet_affine {H N : ℕ} {A B : Mat N}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (a b : ℝ) (r : ℂ) (hu : a^2+b^2=1) :
    bidet H (tmat A B) ((a + b * Complex.I) * r) ((a - b * Complex.I) * r) =
      ∏ i, (1 + (rad H : ℂ)^2 * r^2 - (rad H : ℂ) * r / 2 *
        ((herm ha hb a b).eigenvalues i : ℂ)) := by
  have hc : ((a : ℂ) + b * Complex.I) * (a - b * Complex.I) = 1 := by
    rw [← sq_sub_sq, mul_pow, Complex.I_sq]
    simpa using congrArg Complex.ofReal hu
  have he : (rad H : ℂ)^2 * ((a + b * Complex.I) * r) * ((a - b * Complex.I) * r) =
      (rad H : ℂ)^2 * r^2 := by
    calc
      _ = (rad H : ℂ)^2 * r^2 * (((a : ℂ) + b * Complex.I) * (a - b * Complex.I)) := by ring
      _ = _ := by rw [hc, mul_one]
  rw [bidet, he, add_assoc, affine_pair ha hb, neg_smul, ← sub_eq_add_neg]
  exact det_affine (herm ha hb a b) _ _


private theorem bracket_eq (H : ℕ) (x θ : ℝ) :
    bracket H x θ =
      q θ + (rad H : ℂ)^2 * (q θ)⁻¹ - (rad H : ℂ) / 2 * x := by
  have hi : (q θ)⁻¹ = Complex.cos θ - Complex.sin θ * Complex.I := by
    rw [q, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.sin_neg,
      Complex.cos_neg, neg_mul, sub_eq_add_neg]
  rw [hi, q, Complex.exp_mul_I, bracket]
  push_cast
  ring

theorem bidet_circle {H N : ℕ} {A B : Mat N}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (a b θ : ℝ) (hu : a^2+b^2=1) :
    bidet H (tmat A B) ((a + b * Complex.I) / q θ) ((a - b * Complex.I) / q θ) =
      ∏ i, (q θ)⁻¹ * bracket H ((herm ha hb a b).eigenvalues i) θ := by
  rw [div_eq_mul_inv, div_eq_mul_inv, bidet_affine ha hb a b _ hu]
  apply Finset.prod_congr rfl
  intro i _
  rw [bracket_eq, mul_sub, mul_add, inv_mul_cancel₀ (show q θ ≠ 0 from Complex.exp_ne_zero _)]
  ring

end Lee.Phase

import Lee.ForeBase

/-! A stationary solution to the constrained minimization problem has a
symmetrizable product.  Conjugating by the square root of the symmetrizer
preserves the difference and produces the required definite block. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.Fore
open Lee.Block Matrix NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {X Y D : Mat n} {p : ℝ}

theorem symmetrizer_positive (hx : X.PosSemidef) (hy : Y.PosDef)
    (hd : D.IsHermitian) (h : X * D + D * Y = Y ^ p) : D.PosDef := by
  have hyp : (Y ^ p).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow Y p hy.isStrictlyPositive)
  apply hd.posDef_iff_eigenvalues_pos.mpr
  intro i
  let v : Fin n → ℂ := ⇑(hd.eigenvectorBasis i)
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <|
    hd.eigenvectorBasis.orthonormal.ne_zero i
  have hv' : D *ᵥ v = hd.eigenvalues i • v := hd.mulVec_eigenvectorBasis i
  have hv'' : star v ᵥ* D = hd.eigenvalues i • star v := by
    have hu := congrArg star hv'
    rwa [star_mulVec, hd.eq, star_smul, star_trivial (hd.eigenvalues i)] at hu
  have he := hyp.dotProduct_mulVec_pos hv
  rw [← h, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul, dotProduct_smul,
    Matrix.dotProduct_mulVec (star v) D, hv'', smul_dotProduct, ← smul_add] at he
  by_contra! hneg
  exact he.not_ge (smul_nonpos_of_nonpos_of_nonneg hneg <|
    add_nonneg (hx.dotProduct_mulVec_nonneg _) (hy.posSemidef.dotProduct_mulVec_nonneg _))

theorem symmetrizer_identities (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hd : D.IsHermitian) (h : X * D + D * Y = Y ^ p) :
    Commute D (X-Y) ∧ D * (X*Y) = (X*Y)ᴴ * D := by
  have hh := congrArg Matrix.conjTranspose h
  have hyp : (Y ^ p).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hx.isHermitian.eq, hy.isHermitian.eq, hd.eq, hyp.isHermitian.eq] at hh
  constructor
  · show D * (X-Y) = (X-Y) * D
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add, add_comm _ (_ * D), h, add_comm, hh]
  · have hc : Commute (Y ^ p) Y := by
      rw [CFC.rpow_eq_cfc_real hy.nonneg]
      exact (Commute.refl Y).cfc_real _
    have h₁ := congrArg (· * Y) hh
    have h₂ := congrArg (Y * ·) h
    rw [Matrix.add_mul, hc.eq, ← h₂, Matrix.mul_add, Matrix.mul_assoc Y D] at h₁
    rw [Matrix.conjTranspose_mul, hy.isHermitian.eq, hx.isHermitian.eq,
      Matrix.mul_assoc Y X, ← Matrix.mul_assoc D X]
    exact add_right_cancel h₁

theorem symmetrizer_represents (hd : D.PosDef)
    (hc : Commute D (X-Y)) (he : D * (X*Y) = (X*Y)ᴴ * D) :
    ∃ B : Mat n, B.IsHermitian ∧ Represents X Y (X-Y) B := by
  let W := CFC.sqrt D
  have hW : W.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt D hd.isStrictlyPositive)
  have hu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hi := Matrix.nonsing_inv_mul W hu
  have hi' := Matrix.mul_nonsing_inv W hu
  have hw : W * W = D := CFC.sqrt_mul_sqrt_self D hd.posSemidef.nonneg
  have hwc : Commute W (X-Y) := by
    unfold W
    rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hd.posSemidef.nonneg]
    exact hc.cfc_real _
  let B := W * (X*Y) * W⁻¹
  have hwB : B * W = W * (X*Y) := by
    unfold B
    rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  refine ⟨B, ?_, ?_⟩
  · show Bᴴ = B
    apply hW.isUnit.mul_left_cancel
    apply hW.isUnit.mul_right_cancel
    rw [Matrix.mul_assoc W B W, hwB, ← Matrix.mul_assoc W W, hw, he]
    unfold B
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hW.isHermitian.eq, hW.isHermitian.inv.eq,
      ← Matrix.mul_assoc W W⁻¹, hi', Matrix.one_mul, Matrix.mul_assoc, hw]
  · intro t a b
    apply mul_right_cancel₀ hu.ne_zero
    conv_rhs => rw [mul_comm]
    rw [← Matrix.det_mul, ← Matrix.det_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, hwB, hwc.eq]

theorem stationary_block (hp : 0 < p) (hx : X.PosSemidef) (hy : Y.PosDef)
    (hd : D.IsHermitian) (h : X * D + D * Y = Y ^ p) :
    ∃ Z : Mat n, Z.PosSemidef ∧
      schattenNorm p Z ^ p = fidelityPower p X Y ∧
      negTrace p (linearize (X-Y) Z) = spectralSum (fun x => x ^ p) Y := by
  obtain ⟨hc,he⟩ := symmetrizer_identities hx hy.posSemidef hd h
  obtain ⟨B,hb,hrep⟩ := symmetrizer_represents (symmetrizer_positive hx hy hd h) hc he
  obtain ⟨Z,hz,_,hv⟩ := hrep.to_block (hx.isHermitian.sub hy.isHermitian)
    hb hx hy.posSemidef
  exact ⟨Z,hz,(schattenNorm_rpow_eq Z hp).trans (hv p hp).1,(hv p hp).2⟩

end Lee.Fore

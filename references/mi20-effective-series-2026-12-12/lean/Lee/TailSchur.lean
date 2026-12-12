import Lee.TailDef
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Spectral counts compare under rectangular compression by the dimension of
a strictly positive subspace. This includes the Schur complement at any
strictly positive threshold, even if the threshold is an eigenvalue. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}

private theorem tail_card_aux (ha : A.IsHermitian) (t : ℝ) :
    tail A t = (Fintype.card {i // t < ha.eigenvalues i} : ℝ) := by
  rw [tail, spectralSum_eq _ ha, Finset.sum_boole, Fintype.card_subtype]

private theorem rotated_shift (ha : A.IsHermitian) (t : ℝ) :
    let U := (ha.eigenvectorUnitary : Matrix ι ι ℂ)
    Uᴴ * (A - t • 1) * U = diagonal fun i => ((ha.eigenvalues i - t : ℝ) : ℂ) := by
  let U := (ha.eigenvectorUnitary : Matrix ι ι ℂ)
  have he : Uᴴ * A * U = diagonal (fun i => (ha.eigenvalues i : ℂ)) := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      ha.conjStarAlgAut_star_eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self ha.eigenvectorUnitary
  have hs : t • (1 : Matrix ι ι ℂ) = diagonal (fun _ => (t:ℂ)) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    simp [Pi.smul_def]
  change Uᴴ * (A - t • 1) * U = _
  rw [Matrix.mul_sub, Matrix.sub_mul, he, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hu, hs, Matrix.diagonal_sub]
  simp

private theorem positive_columns (ha : A.IsHermitian) (t : ℝ) :
    ∃ V : Matrix ι {i // t < ha.eigenvalues i} ℂ, (Vᴴ * (A - t • 1) * V).PosDef := by
  let e : {i // t < ha.eigenvalues i} → ι := Subtype.val
  let U := (ha.eigenvectorUnitary : Matrix ι ι ℂ)
  refine ⟨U.submatrix id e, ?_⟩
  have h : (U.submatrix id e)ᴴ * (A - t • 1) * U.submatrix id e =
      (Uᴴ * (A - t • 1) * U).submatrix e e := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul _ _ e id e Function.bijective_id,
      Matrix.submatrix_mul _ _ e id id Function.bijective_id]
    rfl
  rw [h, show Uᴴ * (A - t • 1) * U = _ from rotated_shift ha t,
    Matrix.submatrix_diagonal _ _ Subtype.val_injective]
  apply Matrix.PosDef.diagonal
  intro i
  exact Complex.pos_iff.mpr ⟨sub_pos.mpr i.property, rfl⟩

omit [DecidableEq ι] in
private theorem positive_compression_bound (hb : B.IsHermitian) (s : ℝ)
    (W : Matrix κ ι ℂ) (hw : (Wᴴ * (B - s • 1) * W).PosDef) :
    Fintype.card ι ≤ Fintype.card {j // s < hb.eigenvalues j} := by
  let U := (hb.eigenvectorUnitary : Matrix κ κ ℂ)
  let D := diagonal (fun j => ((hb.eigenvalues j - s : ℝ) : ℂ))
  let C := Uᴴ * W
  let e : {j // s < hb.eigenvalues j} → κ := Subtype.val
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hb.eigenvectorUnitary
  have hc : (Cᴴ * D * C).PosDef := by
    have hd : D = Uᴴ * (B - s • 1) * U := (rotated_shift hb s).symm
    rw [hd, show C = Uᴴ * W from rfl, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hu, one_mul,
      Matrix.mul_assoc Wᴴ, Matrix.mul_assoc (B - s • 1), ← Matrix.mul_assoc U Uᴴ, hu,
      Matrix.one_mul, ← Matrix.mul_assoc]
    exact hw
  have hinj : Function.Injective (C.submatrix e id).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv0
    have hp := hc.dotProduct_mulVec_pos hv0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec] at hp
    apply (not_le_of_gt hp)
    unfold dotProduct
    apply Finset.sum_nonpos
    intro j _
    rw [Pi.star_apply, Matrix.mulVec_diagonal]
    by_cases hj : s < hb.eigenvalues j
    · have hzero : (C *ᵥ v) j = 0 := congrFun hv (⟨j,hj⟩ : {j // s < hb.eigenvalues j})
      simp [hzero]
    have hn : ((hb.eigenvalues j - s : ℝ) : ℂ) ≤ 0 :=
      Complex.nonpos_iff.mpr ⟨sub_nonpos.mpr (le_of_not_gt hj), rfl⟩
    rw [mul_left_comm]
    exact mul_nonpos_of_nonpos_of_nonneg hn (star_mul_self_nonneg _)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Compare the two strict spectral counts by any rectangular compression
dominating the shifted matrix on the left. -/
theorem tail_compress (ha : A.IsHermitian) (hb : B.IsHermitian)
    (t s : ℝ) (C : Matrix κ ι ℂ) (h : A - t • 1 ≤ Cᴴ * (B - s • 1) * C) :
    tail A t ≤ tail B s := by
  obtain ⟨V,hv⟩ := positive_columns ha t
  have hinc := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub, Matrix.sub_mul] at hinc
  have hsum := hv.add_posSemidef hinc
  rw [add_sub_cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul,
    Matrix.mul_assoc _ C V] at hsum
  rw [tail_card_aux ha, tail_card_aux hb]
  exact_mod_cast positive_compression_bound hb s (C * V) hsum

theorem tail_mono {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : A ≤ B) (t : ℝ) : tail A t ≤ tail B t := by
  apply tail_compress ha hb t t 1
  simpa only [conjTranspose_one, one_mul, mul_one] using sub_le_sub h (le_refl (t • (1 : Matrix ι ι ℂ)))

private theorem shifted_linearize (x : Input) (t : ℝ) :
    -linearize x.Q x.Z - t • 1 =
      fromBlocks (-x.Q - t • 1) (-x.Z) (-x.Z) (-(t • 1)) := by
  unfold linearize
  rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
    fromBlocks_neg, fromBlocks_add, x.hZ.isHermitian.eq]
  simp [sub_eq_add_neg]

private theorem schur_upper (x : Input) {t : ℝ} (ht : 0 < t) :
    -linearize x.Q x.Z - t • 1 ≤
      (fromCols (1 : Matrix (Fin x.n) (Fin x.n) ℂ) (0 : Matrix (Fin x.n) (Fin x.n) ℂ))ᴴ *
      (x.pencil (-1) t⁻¹ - t • 1) * (fromCols 1 0) := by
  let L := fromCols x.Z (t • (1 : Matrix (Fin x.n) (Fin x.n) ℂ))
  apply Matrix.le_iff.mpr
  have hh : (t⁻¹ • (Lᴴ * L)).PosSemidef :=
    (posSemidef_conjTranspose_mul_self L).smul (inv_nonneg.mpr ht.le)
  rw [shifted_linearize, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul, fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg,
    fromBlocks_add]
  unfold L at hh
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    fromBlocks_smul, x.hZ.isHermitian.eq, conjTranspose_smul, conjTranspose_one, star_trivial,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.one_mul, inv_smul_smul₀ ht.ne', inv_smul_smul₀ ht.ne'] at hh
  simp only [Input.pencil, neg_one_smul, conjTranspose_one, conjTranspose_zero, one_mul, zero_mul,
    mul_one, mul_zero, neg_neg, zero_add]
  have hc : -x.Q + t⁻¹ • (x.Z * x.Z) - t • 1 + -(-x.Q - t • 1) = t⁻¹ • (x.Z * x.Z) := by
    abel
  rw [hc]
  exact hh

private theorem schur_lower (x : Input) {t : ℝ} (ht : 0 < t) :
    let V := fromRows (1 : Matrix (Fin x.n) (Fin x.n) ℂ) (-(t⁻¹ • x.Z))
    x.pencil (-1) t⁻¹ - t • 1 ≤ Vᴴ * (-linearize x.Q x.Z - t • 1) * V := by
  dsimp only
  rw [shifted_linearize, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.mul_assoc, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [conjTranspose_one, one_mul, mul_one, neg_mul_neg, Matrix.mul_smul,
    Matrix.smul_mul, inv_smul_smul₀ ht.ne', neg_add_cancel, mul_zero, add_zero,
    Input.pencil, neg_one_smul]
  exact le_of_eq (by abel)

/-- At a positive threshold the bottom diagonal block of the shift is
strictly negative. Its elimination preserves the positive index. -/
theorem tail_schur (x : Input) {t : ℝ} (ht : 0 < t) :
    tail (-linearize x.Q x.Z) t = tail (x.pencil (-1) t⁻¹) t := by
  have hp : (x.pencil (-1) t⁻¹).IsHermitian := by
    unfold Input.pencil
    rw [neg_one_smul, ← pow_two]
    exact x.hQ.neg.add ((x.hZ.isHermitian.pow 2).smul (star_trivial _))
  have hb := (Lee.Block.hermitian x.hQ x.Z).neg
  exact le_antisymm (tail_compress hb hp t t _ (schur_upper x ht))
    (tail_compress hp hb t t _ (schur_lower x ht))

end Lee.Cert

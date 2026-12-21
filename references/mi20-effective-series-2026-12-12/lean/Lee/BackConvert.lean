import Lee.BackGraph

/-! Conversion at a stationary point. The upper block of the invariant
graph commutes with the difference, giving a simultaneous similarity of
the two determinant pencils. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Lee.Back
open Lee.Block Matrix NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X Y Q Z S : Matrix ι ι ℂ} {M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}

theorem split_sqrt (hz : Z.PosDef) (s : Split (linearize Q Z) M)
    (hc : Commute Q M.toBlocks₁₁) :
    IsUnit (CFC.sqrt M.toBlocks₁₁) ∧ Commute Q (CFC.sqrt M.toBlocks₁₁) := by
  have hd : M.toBlocks₁₁.PosSemidef := by
    rw [← topEmb_block]
    exact s.hM.conjTranspose_mul_mul_same _
  constructor
  · have hh : IsUnit (CFC.sqrt M.toBlocks₁₁ * CFC.sqrt M.toBlocks₁₁) := by
      rw [CFC.sqrt_mul_sqrt_self _ hd.nonneg]
      exact split_top_unit hz s
    exact (IsUnit.mul_iff.mp hh).1
  · rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hd.nonneg]
    exact (hc.symm.cfc (by rw [hd.isHermitian.isSelfAdjoint]; exact hc.symm) _).symm

omit [DecidableEq ι] in
theorem graph_relation {V : Matrix (ι ⊕ ι) ι ℂ}
    (hv : V.toRows₁ = S) (he : linearize Q Z * V = -(V * Y))
    (hc : Commute Q S) : (Z * Zᴴ) * S = S * ((Q + Y) * Y) := by
  rw [← fromRows_toRows V, hv, linearize, fromBlocks_mul_fromRows,
    fromRows_mul, fromRows_neg, Matrix.zero_mul, add_zero, fromRows_ext_iff] at he
  obtain ⟨h₁,h₂⟩ := he
  calc
    _ = -(Z * V.toRows₂) * Y := by
      rw [Matrix.mul_assoc, h₂, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = (Q * S + S * Y) * Y := by
      congr 1
      rw [show Z * V.toRows₂ = -(S * Y) - Q * S from by rw [← h₁]; abel]
      abel
    _ = S * ((Q + Y) * Y) := by rw [hc.eq, ← Matrix.mul_add, Matrix.mul_assoc]

theorem relation_rep (hx : X = Q + Y) (hs : IsUnit S) (hc : Commute Q S)
    (he : (Z * Zᴴ) * S = S * (X * Y)) : Represents X Y Q (Z * Zᴴ) := by
  intro t a b
  rw [show X - Y = Q by rw [hx, add_sub_cancel_right]]
  have hh : (t • 1 - a • Q - b • (Z * Zᴴ)) * S =
      S * (t • 1 - a • Q - b • (X * Y)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hc.eq, he,
      Matrix.mul_one, Matrix.one_mul]
  have h := congrArg Matrix.det hh
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm S.det] at h
  exact mul_right_cancel₀ ((S.isUnit_iff_isUnit_det.mp hs).ne_zero) h

theorem relation_psd (hz : Z.PosDef) (hx : X.IsHermitian) (hy : Y.PosSemidef)
    (hs : IsUnit S) (he : (Z * Zᴴ) * S = S * (X * Y))
    (hr : Represents X Y Q (Z * Zᴴ)) : X.PosSemidef := by
  let W := CFC.sqrt Y
  have hw : W.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hu : IsUnit Y := by
    have hu' : IsUnit (S * (X * Y)) := by
      rw [← he, hz.isHermitian.eq]
      exact (hz.isUnit.mul hz.isUnit).mul hs
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu').2).2
  have hw' : IsUnit W := (IsUnit.mul_iff.mp (show IsUnit (W * W) by
    rw [show W * W = Y from CFC.sqrt_mul_sqrt_self _ hy.nonneg]
    exact hu)).1
  have hdet := (W.isUnit_iff_isUnit_det).mp hw'
  have hwx : (W * X * W).IsHermitian := by
    simpa only [hw.isHermitian.eq] using Matrix.isHermitian_mul_mul_conjTranspose W hx
  have hz' := Matrix.posSemidef_self_mul_conjTranspose Z
  have hp : (W * X * W).PosSemidef := by
    rw [hwx.posSemidef_iff_eigenvalues_nonneg,
      (hwx.eigenvalues_eq_eigenvalues_iff hz'.isHermitian).mpr
        ((sandwich_charpoly X hy).trans hr.right_charpoly.symm)]
    exact hz'.eigenvalues_nonneg
  have hp' := hp.mul_mul_conjTranspose_same W⁻¹
  rwa [hw.isHermitian.inv.eq, Matrix.mul_assoc W X W,
    Matrix.nonsing_inv_mul_cancel_left _ _ hdet,
    Matrix.mul_nonsing_inv_cancel_right _ _ hdet] at hp'

/-- The two objective terms agree exactly at a stationary point. -/
theorem stationary_pair {n : ℕ} {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    {Q Z : Matrix (Fin n) (Fin n) ℂ} (hq : Q.IsHermitian) (hz : Z.PosDef)
    (hc : Commute Q (cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) (linearize Q Z)).toBlocks₁₁) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef ∧ Y.PosSemidef ∧ X-Y = Q ∧
      fidelityPower p X Y = schattenNorm p Z ^ p ∧
      spectralSum (fun x => x ^ p) Y = negTrace p (linearize Q Z) := by
  obtain ⟨s⟩ := has_split (hermitian hq Z) hp hp'
  obtain ⟨V,Y,hy,hv,he⟩ := split_lift hz s
  obtain ⟨hu,hs⟩ := split_sqrt hz s hc
  have hg := graph_relation hv he hs
  have hr := relation_rep rfl hu hs hg
  have hx := relation_psd hz (hq.add hy.isHermitian) hy hu hg hr
  have hp₀ := zero_lt_one.trans hp
  refine ⟨Q+Y,Y,hx,hy, add_sub_cancel_right Q Y, ?_, (hr.negTrace_eq rfl hx hy hp₀).symm⟩
  rw [schattenNorm_rpow_eq Z hp₀]
  unfold fidelityPower spectralSum
  rw [sandwich_charpoly _ hy, ← hr.right_charpoly, Matrix.charpoly_mul_comm Z Zᴴ]

end Lee.Back

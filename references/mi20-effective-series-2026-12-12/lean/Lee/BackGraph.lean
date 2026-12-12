import Lee.Localize
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Spectral graph of the negative subspace when the off-diagonal block
is invertible. No dimension count or continuous choice of eigenvectors is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Lee.Back
open Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem psd_annihilate {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    {B : Matrix ι κ ℂ} (h : Bᴴ * A * B = 0) : A * B = 0 := by
  let S := CFC.sqrt A
  have hs : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : S * S = A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have h₀ : S * B = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, hs.isHermitian.eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc Bᴴ, he, h]
  rw [← he, Matrix.mul_assoc, h₀, Matrix.mul_zero]

/-- Only the algebraic properties of the spectral splitting used below. -/
structure Split (H M : Matrix ι ι ℂ) where
  P : Matrix ι ι ℂ
  N : Matrix ι ι ℂ
  B : Matrix ι ι ℂ
  hP : P.PosSemidef
  hN : N.PosSemidef
  hM : M.PosSemidef
  diff : H = P - N
  orth : N * P = 0
  cut : P * M = 0
  fac : N = B * M
  grad : (-(H * M)).PosSemidef

theorem has_split {H : Matrix ι ι ℂ} (hh : H.IsHermitian) {p : ℝ} (hp : 1 < p)
    (hp' : p < 2) :
    Nonempty (Split H (cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) H)) := by
  let g := fun x : ℝ => max x 0
  let f := fun x : ℝ => max (-x) 0
  let m := fun x : ℝ => f x ^ (p-1)
  let b := fun x : ℝ => f x ^ (2-p)
  have hc : ∀ F : ℝ → ℝ, ContinuousOn F (spectrum ℝ H) :=
    Matrix.finite_real_spectrum.continuousOn
  have h0 (x : ℝ) : 0 ≤ f x := le_max_right _ _
  have h1 (x : ℝ) : 0 ≤ m x := Real.rpow_nonneg (h0 x) _
  have he : H = cfc g H - cfc f H := by
    rw [← cfc_sub _ _ _ (hc _) (hc _)]
    refine (cfc_id ℝ H hh.isSelfAdjoint).symm.trans (cfc_congr ?_)
    intro x _
    dsimp [f,g]
    grind
  have hc₀ : cfc g H * cfc m H = 0 := by
    rw [← cfc_mul _ _ _ (hc _) (hc _)]
    refine (cfc_congr ?_).trans (cfc_zero ℝ H)
    intro x _
    change g x * m x = 0
    rcases le_total x 0 with h|h
    · simp [g, max_eq_right h]
    · simp [m,f,max_eq_right (neg_nonpos.mpr h), Real.zero_rpow (sub_pos.mpr hp).ne']
  refine ⟨⟨cfc g H, cfc f H, cfc b H, ?_, ?_, ?_, he, ?_, hc₀, ?_, ?_⟩⟩
  · exact Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg (fun _ _ => le_max_right _ _))
  · exact Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg (fun x _ => h0 x))
  · exact Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg (fun x _ => h1 x))
  · rw [← cfc_mul _ _ _ (hc _) (hc _)]
    refine (cfc_congr ?_).trans (cfc_zero ℝ H)
    intro x _
    change f x * g x = 0
    rcases le_total x 0 with h|h
    · simp [g, max_eq_right h]
    · simp [f, max_eq_right (neg_nonpos.mpr h)]
  · change cfc f H = cfc b H * cfc m H
    rw [← cfc_mul _ _ _ (hc _) (hc _)]
    apply cfc_congr
    intro x _
    dsimp [b,m]
    rw [← Real.rpow_add_of_nonneg (h0 x) (sub_nonneg.mpr hp'.le)
      (sub_nonneg.mpr hp.le), show 2-p+(p-1) = 1 by ring, Real.rpow_one]
  · change (-(H * cfc m H)).PosSemidef
    have hh' : H * cfc m H = -(cfc f H * cfc m H) := by
      conv_lhs => lhs; rw [he]
      rw [Matrix.sub_mul, hc₀, zero_sub]
    rw [hh', neg_neg, ← cfc_mul _ _ _ (hc _) (hc _)]
    exact Matrix.nonneg_iff_posSemidef.mp
      (cfc_nonneg (fun x _ => mul_nonneg (h0 x) (h1 x)))

variable {Q Z : Matrix ι ι ℂ} {M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}

def topEmb (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ ι) ι ℂ := fromRows 1 0

theorem topEmb_mul (V : Matrix (ι ⊕ ι) ι ℂ) :
    (topEmb ι)ᴴ * V = V.toRows₁ := by
  conv_lhs => rhs; rw [← fromRows_toRows V]
  rw [topEmb, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp

theorem topEmb_block (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    (topEmb ι)ᴴ * A * topEmb ι = A.toBlocks₁₁ := by
  conv_lhs => lhs; rhs; rw [← fromBlocks_toBlocks A]
  simp [topEmb, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem bottom_null {V : Matrix (ι ⊕ ι) ι ℂ} (hv : (topEmb ι)ᴴ * V = 0) :
    Vᴴ * linearize Q Z * V = 0 := by
  rw [topEmb_mul] at hv
  conv_lhs => rw [← fromRows_toRows V, hv]
  simp [linearize, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem bottom_vanish (hz : Z.PosDef) {V : Matrix (ι ⊕ ι) ι ℂ}
    (hv : (topEmb ι)ᴴ * V = 0) (hh : linearize Q Z * V = 0) : V = 0 := by
  rw [topEmb_mul] at hv
  rw [← fromRows_toRows V, hv] at hh ⊢
  simp only [linearize, fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul,
    zero_add] at hh
  have h : Z * V.toRows₂ = 0 := by
    exact congrArg Matrix.toRows₁ hh
  have h' : V.toRows₂ = 0 := hz.isUnit.mul_right_inj.mp (h.trans (Matrix.mul_zero _).symm)
  rw [h', fromRows_zero]

theorem split_top_unit (hz : Z.PosDef) (s : Split (linearize Q Z) M) :
    IsUnit M.toBlocks₁₁ := by
  suffices hh : ∀ B : Matrix ι ι ℂ, M.toBlocks₁₁ * B = 0 → B = 0 by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply Matrix.isLeftRegular_iff_mulVec_injective.mp
    intro B C h
    dsimp only at h
    exact sub_eq_zero.mp (hh (B-C) (by rw [Matrix.mul_sub, h, sub_self]))
  intro B h
  let E := topEmb ι
  let H := linearize Q Z
  let V := fromRows (0 : Matrix ι ι ℂ) (Z⁻¹ * B)
  have he : H * V = E * B := by
    simp [H,V,E,topEmb,linearize, fromBlocks_mul_fromRows, fromRows_mul,
      Matrix.mul_nonsing_inv_cancel_left _ _ ((Z.isUnit_iff_isUnit_det).mp hz.isUnit)]
  have he' : Eᴴ * V = 0 := by
    rw [topEmb_mul]
    rfl
  have hm : M * (H * V) = 0 := by
    rw [he]
    apply psd_annihilate s.hM
    rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc (Eᴴ * M), topEmb_block, h, Matrix.mul_zero]
  have hn : s.N * (H * V) = 0 := by
    rw [s.fac, Matrix.mul_assoc, hm, Matrix.mul_zero]
  have hn' : s.N * V = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, s.hN.isHermitian.eq, Matrix.mul_assoc]
    rw [show H = s.P - s.N from s.diff, Matrix.sub_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc, s.orth, Matrix.zero_mul, zero_sub, neg_eq_zero] at hn
    rw [hn, Matrix.mul_zero]
  have hp : s.P * V = 0 := by
    apply psd_annihilate s.hP
    have hh : Vᴴ * H * V = 0 := bottom_null he'
    rwa [show H = s.P - s.N from s.diff, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc Vᴴ s.N, hn', Matrix.mul_zero, sub_zero] at hh
  have hv : H * V = 0 := by
    rw [show H = s.P - s.N from s.diff, Matrix.sub_mul, hp, hn', sub_zero]
  have hu : E * B = 0 := he.symm.trans hv
  rw [show E = fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ) from rfl, fromRows_mul,
    Matrix.one_mul] at hu
  exact congrArg Matrix.toRows₁ hu

theorem split_graph (hz : Z.PosDef) (s : Split (linearize Q Z) M)
    {V : Matrix (ι ⊕ ι) ι ℂ} (hv : (topEmb ι)ᴴ * V = 0) (hP : s.P * V = 0) :
    V = 0 := by
  have hn : s.N * V = 0 := by
    apply psd_annihilate s.hN
    have hh : Vᴴ * linearize Q Z * V = 0 := bottom_null hv
    rwa [s.diff, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Vᴴ s.P, hP,
      Matrix.mul_zero, zero_sub, neg_eq_zero] at hh
  apply bottom_vanish (Q:=Q) hz hv
  rw [s.diff, Matrix.sub_mul, hP, hn, sub_zero]

theorem split_lift (hz : Z.PosDef) (s : Split (linearize Q Z) M) :
    ∃ (V : Matrix (ι ⊕ ι) ι ℂ) (Y : Matrix ι ι ℂ), Y.PosSemidef ∧
      V.toRows₁ = CFC.sqrt M.toBlocks₁₁ ∧ linearize Q Z * V = -(V * Y) := by
  let D := M.toBlocks₁₁
  let S := CFC.sqrt D
  let H := linearize Q Z
  let E := topEmb ι
  have hd : D.PosSemidef := by
    rw [show D = Eᴴ * M * E from (topEmb_block M).symm]
    exact s.hM.conjTranspose_mul_mul_same E
  have hs : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs' : S * S = D := CFC.sqrt_mul_sqrt_self _ hd.nonneg
  have hu : IsUnit S := (IsUnit.mul_iff.mp
    (show IsUnit (S*S) by rw [hs']; exact split_top_unit hz s)).1
  have hdet := (S.isUnit_iff_isUnit_det).mp hu
  let T := E * S⁻¹
  let V := M * T
  let Y := Tᴴ * (-(H * M)) * T
  have hy : Y.PosSemidef := s.grad.conjTranspose_mul_mul_same T
  have hv : Eᴴ * V = S := by
    dsimp only [V,T]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, topEmb_block]
    change D * S⁻¹ = S
    rw [← hs', Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
  refine ⟨V,Y,hy,(topEmb_mul V).symm.trans hv, ?_⟩
  apply eq_neg_iff_add_eq_zero.mpr
  apply split_graph hz s
  · rw [Matrix.mul_add, ← Matrix.mul_assoc Eᴴ V, hv]
    dsimp only [Y,T,V,H]
    rw [conjTranspose_mul, hs.isHermitian.inv.eq,
      ← Matrix.mul_assoc S, ← Matrix.mul_assoc S, ← Matrix.mul_assoc S,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc Eᴴ, Matrix.mul_assoc, add_neg_cancel]
  · have hp : s.P * H = s.P * s.P := by
      have hh := congrArg Matrix.conjTranspose s.orth
      rw [conjTranspose_mul, s.hN.isHermitian.eq, s.hP.isHermitian.eq,
        conjTranspose_zero] at hh
      rw [show H = s.P - s.N from s.diff, Matrix.mul_sub, hh, sub_zero]
    have hv' : s.P * V = 0 := by
      dsimp only [V]
      rw [← Matrix.mul_assoc, s.cut, Matrix.zero_mul]
    rw [Matrix.mul_add, ← Matrix.mul_assoc s.P, hp, Matrix.mul_assoc, hv',
      Matrix.mul_zero, ← Matrix.mul_assoc, hv', Matrix.zero_mul, add_zero]

end Lee.Back

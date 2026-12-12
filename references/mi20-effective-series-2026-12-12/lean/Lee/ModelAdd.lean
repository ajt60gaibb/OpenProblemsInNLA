import Lee.Model

/-!
Direct sums of pairs add both objective traces and concatenate the
nonzero positive and negative spectra. The index type can be replaced
by a finite initial segment without changing these data.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem fidelity_eq (p : ℝ) (X Y : Matrix ι ι ℂ) (hy : Y.PosSemidef) :
    fidelityPower p X Y = spectralSum (fun x => x ^ (p/2)) (X * Y) := by
  rw [fidelityPower, spectralSum, spectralSum, sandwich_charpoly X hy]

/-- Any finite index type can be used to realize the specified spectral data. -/
theorem model_of_pair (p : ℝ) (X Y : Matrix ι ι ℂ) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    Model p (Fintype.card ι) (pos (X-Y)) (neg (X-Y))
      (fidelityPower p X Y) (spectralSum (fun x => x ^ p) Y) := by
  let e := Fintype.equivFin ι
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hc (A : Matrix ι ι ℂ) : (φ A).charpoly = A.charpoly := charpoly_reindex e A
  have hx' : (φ X).PosSemidef := hx.submatrix e.symm
  have hy' : (φ Y).PosSemidef := hy.submatrix e.symm
  refine ⟨_, le_rfl, φ X, φ Y, hx', hy', ?_, ?_, ?_, ?_⟩
  · rw [← map_sub, pos, pos, spec, spec, hc]
  · rw [← map_sub, neg, neg, ← map_neg, pos, pos, spec, spec, hc]
  · rw [fidelity_eq _ _ _ hy', fidelity_eq _ _ _ hy, ← map_mul, spectralSum, spectralSum, hc]
  · rw [spectralSum, spectralSum, hc]

private theorem block_psd {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) : (fromBlocks X 0 0 Y).PosSemidef := by
  have hx' := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hy' := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  simpa only [fromBlocks_conjTranspose, hx'.eq, hy'.eq, conjTranspose_zero,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    CFC.sqrt_mul_sqrt_self X hx.nonneg, CFC.sqrt_mul_sqrt_self Y hy.nonneg] using
    posSemidef_conjTranspose_mul_self (fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y))

private theorem block_roots (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    (fromBlocks X 0 0 Y).charpoly.roots = X.charpoly.roots + Y.charpoly.roots := by
  rw [charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
    (mul_ne_zero (charpoly_monic X).ne_zero (charpoly_monic Y).ne_zero)]

/-- Orthogonal direct sum of two positive pairs. -/
theorem Model.add {p u v u' v' : ℝ} {n n' : ℕ} {P N P' N' : Multiset ℝ}
    (h : Model p n P N u v) (h' : Model p n' P' N' u' v') :
    Model p (n+n') (P+P') (N+N') (u+u') (v+v') := by
  obtain ⟨k,hk,X,Y,hx,hy,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨l,hl,A,B,ha,hb,rfl,rfl,rfl,rfl⟩ := h'
  have hab := block_psd hy hb
  have hs := model_of_pair p _ _ (block_psd hx ha) hab
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hs
  have hh : Model p (k+l) (pos (X-Y) + pos (A-B)) (neg (X-Y) + neg (A-B))
      (fidelityPower p X Y + fidelityPower p A B)
      (spectralSum (fun x => x ^ p) Y + spectralSum (fun x => x ^ p) B) := by
    simpa only [fidelity_eq _ _ _ hab, fidelity_eq _ _ _ hy, fidelity_eq _ _ _ hb,
      neg, pos, spec, spectralSum, sub_eq_add_neg, fromBlocks_neg, neg_zero, fromBlocks_add,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      block_roots, Multiset.map_add, Multiset.sum_add, Multiset.filter_add] using hs
  obtain ⟨d,hd,Z,W,hzw⟩ := hh
  exact ⟨d,hd.trans (Nat.add_le_add hk hl),Z,W,hzw⟩

end Lee.Pair

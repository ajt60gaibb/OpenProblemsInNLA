import Lee.RowFidelity
import Lee.Neutral

/-!
Reconstruct a Lee tuple from a neutral pair without increasing the order.
The proof uses positive square roots and allows both matrices to be singular.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Neutral

open NLA.MI20 Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder
variable {m n : ℕ} {p : ℝ} {X Y : Matrix (Fin n) (Fin n) ℂ}

private theorem gram_factor (V W E : Matrix (Fin n) (Fin n) ℂ)
    (hv : V.IsHermitian) (hw : W.IsHermitian) (he : E.IsHermitian) :
    (V * E * W)ᴴ * (V * E * W) = W * (E * (V * V) * E) * W := by
  simp only [Matrix.conjTranspose_mul, hv.eq, hw.eq, he.eq, Matrix.mul_assoc]

/-- An explicit reconstruction with matrix identities before taking powers. -/
theorem of_projections (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hn : IsNeutral m (X - Y)) :
    ∃ A : Tuple m n, (∑ i, A i) = CFC.sqrt X * CFC.sqrt Y ∧
      (∑ i, matrixAbs (A i)) = Y := by
  obtain ⟨E,he,ho,hs,h⟩ := hn
  let V := CFC.sqrt X
  let W := CFC.sqrt Y
  have hv : V.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hw : W.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hv2 : V * V = X := CFC.sqrt_mul_sqrt_self _ hx.nonneg
  have hw2 : W * W = Y := CFC.sqrt_mul_sqrt_self _ hy.nonneg
  let A : Tuple m n := fun i => V * E i * W
  have ha (i : Fin m) : matrixAbs (A i) = W * E i * W := by
    have hei : (E i).PosSemidef := by
      have ht := posSemidef_conjTranspose_mul_self (E i)
      rwa [(he i).eq, ho, ite_eq_left rfl] at ht
    have hz : (W * E i * W).PosSemidef := by
      simpa only [hw.eq] using hei.mul_mul_conjTranspose_same W
    apply posSemidef_eq_of_sq_eq (matrixAbs_posSemidef _) hz
    have hxy : E i * X * E i = E i * Y * E i := by
      simpa only [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] using h i
    unfold A
    rw [matrixAbs_mul_self, gram_factor _ _ _ hv hw (he i), hv2, hxy]
    conv_rhs => lhs; rw [← hz.isHermitian.eq]
    rw [gram_factor _ _ _ hw hw (he i), hw2]
  refine ⟨A, ?_, ?_⟩
  · simp only [A, ← Finset.sum_mul, ← Finset.mul_sum, hs, Matrix.mul_one]
    rfl
  · simp only [ha, ← Finset.sum_mul, ← Finset.mul_sum, hs, Matrix.mul_one, hw2]

/-- The neutral pair's two power sums are attained by the same tuple. -/
theorem reverse (hp : 0 < p) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hn : IsNeutral m (X - Y)) :
    ∃ A : Tuple m n, num p A ^ p = fidelityPower p X Y ∧
      den p A ^ p = spectralSum (fun x => x ^ p) Y := by
  obtain ⟨A,ha,hb⟩ := of_projections hx hy hn
  have hv := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hw := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hv2 := CFC.sqrt_mul_sqrt_self X hx.nonneg
  have hw2 := CFC.sqrt_mul_sqrt_self Y hy.nonneg
  refine ⟨A, ?_, ?_⟩
  · rw [num, ha]
    simpa only [hv.eq, hw.eq, hv2, hw2] using
      (row_fidelity hp (CFC.sqrt X) (CFC.sqrt Y)).symm
  · rw [den, hb]
    simpa only [hw.eq, hw2] using (row_den hp (CFC.sqrt Y)).symm

end Lee.Neutral

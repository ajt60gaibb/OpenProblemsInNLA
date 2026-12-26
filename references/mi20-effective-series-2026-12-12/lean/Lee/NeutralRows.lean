import Lee.Basic
import Mathlib.Analysis.Matrix.Order

/-!
The block-row construction from polar decompositions. The two rectangular
matrices have equal diagonal Gram blocks, while their row products recover
the sum of the inputs and the sum of their moduli.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Neutral

open NLA.MI20 Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {m n : ℕ}

private def row (B : Tuple m n) : Matrix (Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of (fun r c => B c.1 r c.2)

private def coord (n : ℕ) (i : Fin m) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  diagonal (fun c => if c.1 = i then 1 else 0)

private theorem row_mul (B C : Tuple m n) :
    row B * (row C)ᴴ = ∑ i, B i * (C i)ᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, row, of_apply,
    conjTranspose_apply]

private theorem coord_herm (i : Fin m) : (coord n i).IsHermitian := by
  unfold Matrix.IsHermitian
  ext j k
  by_cases h : j = k
  · subst k
    simp [coord]
  · simp [coord, h, Ne.symm h]

private theorem coord_mul (i j : Fin m) :
    coord n i * coord n j = if i = j then coord n i else 0 := by
  ext a b
  simp only [coord, Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    by_cases h' : a.1 = i <;> simp [h', Matrix.diagonal_apply]
  by_cases h' : a.1 = i
  · simp [h, h', Matrix.diagonal_apply]
  simp [h, h']

private theorem coord_sum : (∑ i : Fin m, coord n i) = 1 := by
  ext a b
  by_cases h : a = b <;> simp [Matrix.sum_apply, coord,
    Matrix.one_apply, h]

private theorem coord_gram (B C : Tuple m n) (i : Fin m)
    (h : (B i)ᴴ * B i = (C i)ᴴ * C i) :
    coord n i * ((row B)ᴴ * row B - (row C)ᴴ * row C) * coord n i = 0 := by
  ext a b
  simp only [coord, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases ha : a.1 = i
  · by_cases hb : b.1 = i
    · simp only [ha, hb, ite_true, one_mul, mul_one, Matrix.sub_apply, sub_eq_zero,
        Matrix.mul_apply, conjTranspose_apply, row, Matrix.of_apply]
      exact congrArg (fun M => M a.2 b.2) h
    · simp [hb]
  · simp [ha]

/-- Every input tuple admits rectangular row factors with a neutral Gram difference. -/
theorem rows (A : Tuple m n) :
    ∃ (V W : Matrix (Fin n) (Fin m × Fin n) ℂ)
      (E : Fin m → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ),
      V * Wᴴ = (∑ i, A i) ∧ W * Wᴴ = (∑ i, matrixAbs (A i)) ∧
      (∀ i, (E i).IsHermitian) ∧
      (∀ i j, E i * E j = if i = j then E i else 0) ∧
      (∑ i, E i = 1) ∧ ∀ i, E i * (Vᴴ * V - Wᴴ * W) * E i = 0 := by
  choose U hu using fun i => exists_unitary_mul_matrixAbs (A i)
  let C : Tuple m n := fun i => CFC.sqrt (matrixAbs (A i))
  let B : Tuple m n := fun i => (U i : Matrix (Fin n) (Fin n) ℂ) * C i
  have hc (i : Fin m) : (C i)ᴴ = C i :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (matrixAbs (A i)))).isHermitian.eq
  have hs (i : Fin m) : C i * C i = matrixAbs (A i) :=
    CFC.sqrt_mul_sqrt_self _ (matrixAbs_posSemidef _).nonneg
  refine ⟨row B, row C, coord n, ?_, ?_, coord_herm, coord_mul, coord_sum, ?_⟩
  · rw [row_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [B, hc, Matrix.mul_assoc, hs]
    exact (hu i).symm
  · rw [row_mul]
    simp only [hc, hs]
  · intro i
    apply coord_gram
    unfold B
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i : Matrix (Fin n) (Fin n) ℂ)ᴴ,
      show (U i : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U i : Matrix (Fin n) (Fin n) ℂ) = 1 from (U i).property.1,
      Matrix.one_mul]

end Lee.Neutral

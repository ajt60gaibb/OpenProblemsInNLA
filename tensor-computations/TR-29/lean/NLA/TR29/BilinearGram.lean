import NLA.TR29.ProductMoments

/-! A nondegenerate weighted bilinear evaluation Gram forces a term count. -/

noncomputable section

namespace NLA.TR29

open Matrix

/-- A product of matrices in the coordinate basis of the Cartesian product. -/
def productMatrix {I B : Type*} [Fintype I] (G : I → Matrix B B ℂ) :
    Matrix (I → B) (I → B) ℂ := fun u v => ∏ i, G i (u i) (v i)

private theorem productMatrix_mul {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    (G F : I → Matrix B B ℂ) : productMatrix G * productMatrix F =
      productMatrix (fun i => G i * F i) := by
  classical
  ext u v
  simp only [productMatrix, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (b : B) => G i (u i) b * F i b (v i))).symm

private theorem productMatrix_one {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    [DecidableEq (I → B)] : productMatrix (fun _ : I => (1 : Matrix B B ℂ)) = 1 := by
  ext u v
  by_cases huv : u = v
  · subst v
    simp [productMatrix]
  · have h : ¬ ∀ i, u i = v i := fun hi => huv (funext hi)
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Matrix.one_apply_ne huv]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- Invertible factors give a nonzero determinant for the full product matrix. -/
theorem productMatrix_det_ne_zero {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (G : I → Matrix B B ℂ) (h : ∀ i, (G i).det ≠ 0) : (productMatrix G).det ≠ 0 := by
  classical
  have hmul : productMatrix G * productMatrix (fun i => (G i)⁻¹) = 1 := by
    rw [productMatrix_mul, ← productMatrix_one (I := I) (B := B)]
    congr 1
    funext i
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h i))
  intro hzero
  have hdet := congrArg Matrix.det hmul
  simp [Matrix.det_mul, hzero] at hdet

/-- Weighted evaluation Gram matrix, with a bilinear rather than Hermitian pairing. -/
def evaluationGram {I : Type*} {r : ℕ} (w : Fin r → ℂ) (v : I → Fin r → ℂ) :
    Matrix I I ℂ := fun a b => ∑ l, w l * v a l * v b l

/-- Nonsingularity of the Gram forces at least as many evaluation nodes as features. -/
theorem card_le_of_evaluationGram {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}
    (w : Fin r → ℂ) (v : I → Fin r → ℂ) (h : (evaluationGram w v).det ≠ 0) :
    Fintype.card I ≤ r := by
  let map : (Fin r → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun x b => ∑ l, w l * x l * v b l
      map_add' := by
        intro x y
        ext b
        simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext b
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring) }
  have hi : LinearIndependent ℂ v := (Matrix.linearIndependent_rows_of_det_ne_zero h).of_comp map
  simpa [Module.finrank_fintype_fun_eq_card] using hi.fintype_card_le_finrank

/-- The basic W moment block already forces the lower bound `2^k`. -/
theorem rank_lower_basic {k r : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    (h : HasDecomposition d r) : 2 ^ k ≤ r := by
  classical
  obtain ⟨γ, w, z, hm⟩ := h.toAffineMoments
  let v (a : Fin k → Fin 2) (l : Fin r) : ℂ := ∏ i, z l i ^ (a i : ℕ)
  let G (i : Fin k) : Matrix (Fin 2) (Fin 2) ℂ :=
    fun a b => if (a : ℕ) + (b : ℕ) = 0 then (d i : ℂ) * γ i
      else if (a : ℕ) + (b : ℕ) = 1 then 1 else 0
  have hG (i : Fin k) : (G i).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [G]
  have heq : evaluationGram w v = productMatrix G := by
    ext a b
    simp only [evaluationGram, v, mul_assoc, ← Finset.prod_mul_distrib, ← pow_add, productMatrix, G]
    exact hm (fun i => (a i : ℕ) + (b i : ℕ)) (fun i => by
      have ha := (a i).isLt
      have hb := (b i).isLt
      have hi := hd i
      omega)
  have hc := card_le_of_evaluationGram w v (heq ▸ productMatrix_det_ne_zero G hG)
  simpa [Fintype.card_fun] using hc

end NLA.TR29

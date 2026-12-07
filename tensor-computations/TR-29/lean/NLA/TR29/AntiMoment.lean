import NLA.TR29.Features
import NLA.TR29.SeriesChart
import TR29.Avoidance

/-! The nonzero anti-diagonal blocks are detected by a one-variable formal expansion. -/

noncomputable section

namespace NLA.TR29

open Polynomial

/-- Number the binary choices outside coordinate i. -/
def otherEquiv {k : ℕ} (i : Fin k) : Fin (2 ^ (k - 1)) ≃ OtherBits i :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    change Fintype.card {j : Fin k // ¬ j = i} = k - 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Unique {j : Fin k // j = i} :=
      { default := ⟨i, rfl⟩
        uniq := fun j => Subtype.ext j.property }
    rw [Fintype.card_unique])).symm

/-- Polynomial moments in the coordinates outside i. -/
def otherPolynomial {k : ℕ} (d : Fin k → ℕ) (t : Fin k → ℂ) (i : Fin k)
    (u v : OtherBits i) (j : Fin k) : ℂ[X] :=
  chartPoly (t j) (extraExponent i 0 u j + extraExponent i 0 v j) (d j - 2)

private theorem otherPolynomial_degree {k : ℕ} (d : Fin k → ℕ) (hd : ∀ j, 2 ≤ d j)
    (t : Fin k → ℂ) (i : Fin k) (u v : OtherBits i) (j : Fin k) (hj : j ≠ i) :
    (otherPolynomial d t i u v j).natDegree ≤ d j := by
  unfold otherPolynomial
  refine (chartPoly_natDegree _ _ _).trans ?_
  simp only [extraExponent, dif_neg hj]
  have h₁ := (u ⟨j, hj⟩).isLt
  have h₂ := (v ⟨j, hj⟩).isLt
  have h₃ := hd j
  omega

/-- The matrix node weights when only coordinate i varies in the chart. -/
def antiNode {k r : ℕ} (d : Fin k → ℕ) (w : Fin r → ℂ) (z : Fin r → Fin k → ℂ)
    (t : Fin k → ℂ) (i : Fin k) (l : Fin r) : Matrix (OtherBits i) (OtherBits i) ℂ :=
  fun u v => w l * ∏ j ∈ Finset.univ.erase i, (otherPolynomial d t i u v j).eval (z l j)

private theorem sum_antiNode {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (hm : MomentRule d γ w z) (i : Fin k) (e : ℕ) (he : e ≤ d i) (u v : OtherBits i) :
    (∑ l, antiNode d w z t i l u v * z l i ^ e) =
      coordinateFunctional (d i) (γ i) (X ^ e) *
        productMatrix (fun j : Other i => localGram (d j) (γ j) (t j)) u v := by
  let p (j : Fin k) : ℂ[X] := if j = i then X ^ e else otherPolynomial d t i u v j
  have hp (j : Fin k) : (p j).natDegree ≤ d j := by
    by_cases hj : j = i
    · subst j
      simpa [p] using he
    · simpa [p, hj] using otherPolynomial_degree d hd t i u v j hj
  have h₁ (l : Fin r) :
      (∏ j, (p j).eval (z l j)) = (∏ j ∈ Finset.univ.erase i,
        (otherPolynomial d t i u v j).eval (z l j)) * z l i ^ e := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hx : (p i).eval (z l i) = z l i ^ e := by simp [p]
    rw [hx]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    simp [p, (Finset.mem_erase.mp hj).1]
  have h₂ :
      (∏ j, coordinateFunctional (d j) (γ j) (p j)) =
        coordinateFunctional (d i) (γ i) (X ^ e) *
          productMatrix (fun j : Other i => localGram (d j) (γ j) (t j)) u v := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hx : p i = X ^ e := by simp [p]
    rw [hx]
    congr 1
    rw [Finset.prod_subtype (p := fun j => j ≠ i) _ (fun j => by simp)]
    unfold productMatrix
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp [p, j.property, otherPolynomial, extraExponent, localGram]
  have h := product_moments (fun j => by have := hd j; omega) hm p hp
  simp_rw [h₁] at h
  rw [h₂] at h
  simpa only [antiNode, mul_assoc] using h

private theorem firstMoment_eq {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (hm : MomentRule d γ w z) (i : Fin k) :
    TR29.matrixMoment (fun l => z l i) (fun l => (antiNode d w z t i l).submatrix (otherEquiv i) (otherEquiv i)) 1 =
      (productMatrix (fun j : Other i => localGram (d j) (γ j) (t j))).submatrix
        (otherEquiv i) (otherEquiv i) := by
  apply Matrix.ext
  intro u v
  change (∑ l, antiNode d w z t i l (otherEquiv i u) (otherEquiv i v) * z l i ^ (1 : ℕ)) = _
  rw [sum_antiNode hd hm i 1 (by have := hd i; omega)]
  simp [coordinateFunctional, Matrix.submatrix]

private theorem higherMoment_eq_zero {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (hm : MomentRule d γ w z) (i : Fin k) (e : ℕ) (he₁ : 1 < e) (he₂ : e ≤ d i) :
    TR29.matrixMoment (fun l => z l i) (fun l => (antiNode d w z t i l).submatrix (otherEquiv i) (otherEquiv i)) e = 0 := by
  apply Matrix.ext
  intro u v
  change (∑ l, antiNode d w z t i l (otherEquiv i u) (otherEquiv i v) * z l i ^ e) = 0
  rw [sum_antiNode hd hm i e he₂]
  simp [coordinateFunctional, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ e by omega, he₁.ne]

/-- The determinant of the one-variable cleared matrix is nonzero at all nonzero fixed chart parameters. -/
theorem antiSeries_det_ne_zero {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (hm : MomentRule d γ w z) (i : Fin k) (ht : ∀ j : Other i, t j ≠ 0) :
    (clearedSeries (d i) (fun l => z l i)
      (fun l => (antiNode d w z t i l).submatrix (otherEquiv i) (otherEquiv i))).det ≠ 0 := by
  apply clearedSeries_det_ne_zero (by have := hd i; omega)
  · rw [firstMoment_eq hd hm i, Matrix.det_submatrix_equiv_self]
    exact productMatrix_det_ne_zero _ (fun j => localGram_det (ht j))
  · exact higherMoment_eq_zero hd hm i

end NLA.TR29

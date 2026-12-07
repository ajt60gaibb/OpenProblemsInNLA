import NLA.TR29.BilinearGram

/-! Bilinear pairings of the rational functions used by the W moment bound. -/

noncomputable section

namespace NLA.TR29

open Polynomial

/-- The local rational test function is a monomial divided by a chart power. -/
def chartFeature {k r : ℕ} (t : Fin k → ℂ) (z : Fin r → Fin k → ℂ)
    (a b : Fin k → ℕ) (l : Fin r) : ℂ :=
  ∏ i, z l i ^ a i / (t i + z l i) ^ b i

/-- The common multiplier clears as much of each denominator as the moment box permits. -/
def chartWeights {k r : ℕ} (d : Fin k → ℕ) (t : Fin k → ℂ)
    (w : Fin r → ℂ) (z : Fin r → Fin k → ℂ) (l : Fin r) : ℂ :=
  w l * ∏ i, (t i + z l i) ^ d i

private theorem chart_cancel (h z : ℂ) (hh : h ≠ 0) (d a₁ b₁ a₂ b₂ : ℕ) :
    h ^ d * (z ^ a₁ / h ^ b₁) * (z ^ a₂ / h ^ b₂) =
      z ^ (a₁ + a₂) * h ^ ((d : ℤ) - b₁ - b₂) := by
  rw [zpow_sub₀ hh, zpow_sub₀ hh, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
  simp only [div_eq_mul_inv]
  ring

theorem pair_chart {k r : ℕ} (d : Fin k → ℕ) (t : Fin k → ℂ) (w : Fin r → ℂ)
    (z : Fin r → Fin k → ℂ) (ht : ∀ i l, t i + z l i ≠ 0) (a₁ b₁ a₂ b₂ : Fin k → ℕ) :
    (∑ l, chartWeights d t w z l * chartFeature t z a₁ b₁ l * chartFeature t z a₂ b₂ l) =
      ∑ l, w l * ∏ i, z l i ^ (a₁ i + a₂ i) *
        (t i + z l i) ^ ((d i : ℤ) - b₁ i - b₂ i) := by
  apply Finset.sum_congr rfl
  intro l _
  simp only [chartWeights, chartFeature, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← mul_assoc]
  exact chart_cancel _ _ (ht i l) _ _ _ _ _

/-- The polynomial factor after cancelling a chart denominator. -/
def chartPoly (t : ℂ) (a b : ℕ) : ℂ[X] := X ^ a * (X + C t) ^ b

theorem chartPoly_natDegree (t : ℂ) (a b : ℕ) : (chartPoly t a b).natDegree ≤ a + b := by
  unfold chartPoly
  calc
    _ ≤ (X ^ a : ℂ[X]).natDegree + ((X + C t) ^ b).natDegree := Polynomial.natDegree_mul_le
    _ ≤ a + b := by
      rw [Polynomial.natDegree_X_pow]
      have h := Polynomial.natDegree_pow_le (p := X + C t) (n := b)
      simp at h
      exact h

theorem chartPoly_eval (t z : ℂ) (a b : ℕ) :
    (chartPoly t a b).eval z = z ^ a * (t + z) ^ b := by
  simp [chartPoly, add_comm]

/-- If all denominators cancel inside the moment box, the pairing factors coordinatewise. -/
theorem pair_chart_polynomial {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ} {w : Fin r → ℂ}
    {z : Fin r → Fin k → ℂ} (hd : ∀ i, 0 < d i) (hm : MomentRule d γ w z)
    (ht : ∀ i l, t i + z l i ≠ 0) (a₁ b₁ a₂ b₂ : Fin k → ℕ)
    (hb : ∀ i, b₁ i + b₂ i ≤ d i)
    (ha : ∀ i, a₁ i + a₂ i + (d i - (b₁ i + b₂ i)) ≤ d i) :
    (∑ l, chartWeights d t w z l * chartFeature t z a₁ b₁ l * chartFeature t z a₂ b₂ l) =
      ∏ i, coordinateFunctional (d i) (γ i)
        (chartPoly (t i) (a₁ i + a₂ i) (d i - (b₁ i + b₂ i))) := by
  rw [pair_chart d t w z ht]
  have hpower (i : Fin k) : ((d i : ℤ) - b₁ i - b₂ i) = ((d i - (b₁ i + b₂ i) : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (hb i)]
    push_cast
    ring
  simp_rw [hpower, zpow_natCast, ← chartPoly_eval]
  apply product_moments hd hm
  exact fun i => (chartPoly_natDegree _ _ _).trans (ha i)

/-- An active-coordinate exponent at least two kills the polynomial moment. -/
theorem chartFunctional_eq_zero (d : ℕ) (γ t : ℂ) (a b : ℕ) (ha : 2 ≤ a) :
    coordinateFunctional d γ (chartPoly t a b) = 0 := by
  unfold coordinateFunctional chartPoly
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  simp [show ¬ a ≤ 0 by omega, show ¬ a ≤ 1 by omega]

/-- The basic block entry has the two possible binary exponents. -/
def localGram (d : ℕ) (γ t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => coordinateFunctional d γ (chartPoly t ((a : ℕ) + (b : ℕ)) (d - 2))

/-- The local Gram factor is invertible whenever the chart parameter is nonzero. -/
theorem localGram_det {d : ℕ} {γ t : ℂ} (ht : t ≠ 0) : (localGram d γ t).det ≠ 0 := by
  have h01 : coordinateFunctional d γ (chartPoly t 1 (d - 2)) = t ^ (d - 2) := by
    unfold coordinateFunctional chartPoly
    rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    simp [Polynomial.coeff_X_add_C_pow]
  rw [Matrix.det_fin_two]
  have h10 : localGram d γ t 1 0 = t ^ (d - 2) := h01
  have h01' : localGram d γ t 0 1 = t ^ (d - 2) := h01
  have h11 : localGram d γ t 1 1 = 0 := chartFunctional_eq_zero d γ t 2 _ (by decide)
  simp [h10, h01', h11, ht]

end NLA.TR29

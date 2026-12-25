import Mathlib

open Matrix
open scoped BigOperators

namespace IV05

def Feasible {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ (X *ᵥ y) i) ∧ ∀ i, 0 ≤ (Y *ᵥ (y + b)) i

/-- The objective of the supporting LP forces complementarity at any optimum. -/
theorem optimal_complementarity {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (b y : Fin n → ℝ) (hX : ∀ i j, i ≠ j → X i j ≤ 0)
    (hY : ∀ i j, i ≠ j → Y i j ≤ 0)
    (hy : Feasible X Y b y)
    (hopt : ∀ z, Feasible X Y b z → (∑ i, y i) ≤ ∑ i, z i) :
    ∀ k, (X *ᵥ y) k * (Y *ᵥ (y + b)) k = 0 := by
  classical
  intro k
  by_contra hn
  have hx : 0 < (X *ᵥ y) k :=
    lt_of_le_of_ne (hy.1 k) (fun h => hn (by rw [← h, zero_mul]))
  have hu : 0 < (Y *ᵥ (y + b)) k :=
    lt_of_le_of_ne (hy.2 k) (fun h => hn (by rw [← h, mul_zero]))
  let δ := min ((X *ᵥ y) k / (|X k k| + 1)) ((Y *ᵥ (y + b)) k / (|Y k k| + 1))
  have hδ : 0 < δ := lt_min (div_pos hx (by positivity)) (div_pos hu (by positivity))
  have hδX : δ * (|X k k| + 1) ≤ (X *ᵥ y) k :=
    (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hδY : δ * (|Y k k| + 1) ≤ (Y *ᵥ (y + b)) k :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  let shift : Fin n → ℝ := Pi.single k δ
  let z := y - shift
  have hz : Feasible X Y b z := by
    have vchange (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
        (M *ᵥ (x - shift)) i = (M *ᵥ x) i - M i k * δ := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      simp [shift, Matrix.mulVec_single]
    constructor
    · intro i
      change 0 ≤ (X *ᵥ (y - shift)) i
      rw [vchange]
      by_cases hi : i = k
      · subst i
        have hk := mul_le_mul_of_nonneg_left (le_abs_self (X k k)) hδ.le
        nlinarith [hδX]
      · linarith [hy.1 i, mul_nonpos_of_nonpos_of_nonneg (hX i k hi) hδ.le]
    · intro i
      change 0 ≤ (Y *ᵥ ((y - shift) + b)) i
      rw [sub_add_eq_add_sub, vchange]
      by_cases hi : i = k
      · subst i
        have hk := mul_le_mul_of_nonneg_left (le_abs_self (Y k k)) hδ.le
        nlinarith [hδY]
      · linarith [hy.2 i, mul_nonpos_of_nonpos_of_nonneg (hY i k hi) hδ.le]
  have hsum : (∑ i, z i) = (∑ i, y i) - δ := by
    simp [z, shift, Finset.sum_sub_distrib]
  linarith [hopt z hz]

/-- The positive and negative parts of the LP output solve the split equation. -/
theorem optimal_solves_split_equation {n : ℕ}
    (P Q X Y : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (hPY : P * Y = 1) (hQX : Q * X = 1)
    (hX : ∀ i j, i ≠ j → X i j ≤ 0) (hY : ∀ i j, i ≠ j → Y i j ≤ 0)
    (hy : Feasible X Y b y)
    (hopt : ∀ z, Feasible X Y b z → (∑ i, y i) ≤ ∑ i, z i) :
    let x := Y *ᵥ (y + b) - X *ᵥ y
    P *ᵥ (fun i => max (x i) 0) - Q *ᵥ (fun i => max (-x i) 0) = b := by
  dsimp only
  have h := optimal_complementarity X Y b y hX hY hy hopt
  have pos : (fun i => max ((Y *ᵥ (y + b) - X *ᵥ y) i) 0) = Y *ᵥ (y + b) := by
    funext i
    change max ((Y *ᵥ (y + b)) i - (X *ᵥ y) i) 0 = (Y *ᵥ (y + b)) i
    rcases mul_eq_zero.mp (h i) with hv | hu
    · rw [hv, sub_zero, max_eq_left (hy.2 i)]
    · rw [hu, zero_sub, max_eq_right (neg_nonpos.mpr (hy.1 i))]
  have neg : (fun i => max (-(Y *ᵥ (y + b) - X *ᵥ y) i) 0) = X *ᵥ y := by
    funext i
    change max (-((Y *ᵥ (y + b)) i - (X *ᵥ y) i)) 0 = (X *ᵥ y) i
    rcases mul_eq_zero.mp (h i) with hv | hu
    · rw [hv, sub_zero, max_eq_right (neg_nonpos.mpr (hy.2 i))]
    · rw [hu, zero_sub, neg_neg, max_eq_left (hy.1 i)]
  rw [pos, neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPY, hQX,
    Matrix.one_mulVec, Matrix.one_mulVec]
  abel

#print axioms optimal_complementarity
#print axioms optimal_solves_split_equation

end IV05

import Lee.TaperDefs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
Symmetry of the polynomial taper converts paired numerator and denominator
estimates into estimates for the entire array of layers.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Taper

private theorem bump_nonneg {L i : ℕ} (hi : i ≤ L) : 0 ≤ bump L i :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hi))

theorem weight_nonneg {p : ℝ} {L i : ℕ} (hi : i ≤ L) : 0 ≤ weight p L i :=
  Real.rpow_nonneg (bump_nonneg hi) _

theorem weight_zero {p : ℝ} (hp : 1 < p) (L : ℕ) : weight p L 0 = 0 := by
  simp [weight, bump, Real.zero_rpow (show 2/p ≠ 0 by positivity)]

theorem weight_end {p : ℝ} (hp : 1 < p) (L : ℕ) : weight p L L = 0 := by
  simp [weight, bump, Real.zero_rpow (show 2/p ≠ 0 by positivity)]

private theorem reflect_weight {p : ℝ} {L i : ℕ} (hi : i ≤ L) :
    weight p L (L-i) = weight p L i := by
  simp [weight, bump, Nat.cast_sub hi, mul_comm]

private theorem reflect_sum {L : ℕ} {p : ℝ} (f : ℝ → ℝ → ℝ) :
    (∑ i ∈ Finset.range L, f (weight p L i) (weight p L (i+1))) =
      ∑ i ∈ Finset.range L, f (weight p L (i+1)) (weight p L i) := by
  apply Eq.trans _ (Finset.sum_range_reflect
    (fun i => f (weight p L (i+1)) (weight p L i)) L)
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [show L - 1 - i + 1 = L - i by omega, show L-1-i = L-(i+1) by omega,
    reflect_weight h.le,reflect_weight h]

private theorem weight_rpow {p : ℝ} (hp : 1 < p) {L i : ℕ} (hi : i ≤ L) :
    (weight p L i)^p = (bump L i)^2 := by
  rw [weight, ← Real.rpow_mul (bump_nonneg hi), div_mul_cancel₀ _ (zero_lt_one.trans hp).ne',
    Real.rpow_two]

private theorem midpoint {p x y : ℝ} (hp : 1 < p) (hp' : p < 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x+y)/2)^2 ≤ ((x^(2/p) + y^(2/p))/2)^p := by
  have hp0 := zero_lt_one.trans hp
  have h := (convexOn_rpow ((one_le_div hp0).mpr hp'.le)).2
    (show x ∈ Set.Ici (0:ℝ) from hx) (show y ∈ Set.Ici (0:ℝ) from hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2*x + 1/2*y = (x+y)/2 by ring,
    show (1:ℝ)/2*x^(2/p) + 1/2*y^(2/p) = (x^(2/p)+y^(2/p))/2 by ring] at h
  have h' := Real.rpow_le_rpow (by positivity) h hp0.le
  rwa [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne', Real.rpow_two] at h'

theorem weighted_sums {p u v : ℝ} {L : ℕ} (hp : 1 < p) (hp' : p < 2) (hu : 0 ≤ u)
    (f g : ℝ → ℝ → ℝ)
    (hf : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2*((a+b)/2)^p*u ≤ f a b + f b a)
    (hg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → g a b + g b a ≤ (a^p+b^p)*v) :
    gain L * u ≤ (∑ i ∈ Finset.range L, f (weight p L (i+1)) (weight p L i)) ∧
    (∑ i ∈ Finset.range L, g (weight p L (i+1)) (weight p L i)) ≤ total L * v := by
  constructor
  · have hh : (∑ i ∈ Finset.range L, 2*((bump L (i+1)+bump L i)/2)^2*u) ≤
        ∑ i ∈ Finset.range L, (f (weight p L (i+1)) (weight p L i)
          + f (weight p L i) (weight p L (i+1))) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (midpoint hp hp' (bump_nonneg (Nat.succ_le_of_lt h)) (bump_nonneg h.le))
        (by norm_num : (0:ℝ) ≤ 2)) hu).trans
        (hf _ _ (weight_nonneg h) (weight_nonneg h.le))
    rw [Finset.sum_add_distrib, reflect_sum f, ← Finset.sum_mul, ← Finset.mul_sum] at hh
    unfold gain
    linarith
  · have hh : (∑ i ∈ Finset.range L, (g (weight p L (i+1)) (weight p L i)
          + g (weight p L i) (weight p L (i+1)))) ≤
        ∑ i ∈ Finset.range L, ((bump L (i+1))^2 + (bump L i)^2)*v := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [← weight_rpow hp (Nat.succ_le_of_lt h), ← weight_rpow hp h.le]
      exact hg _ _ (weight_nonneg h) (weight_nonneg h.le)
    have hshift : (∑ i ∈ Finset.range L, bump L (i+1)^2) =
        ∑ i ∈ Finset.range L, bump L i ^ 2 := by
      have hs := Finset.sum_range_sub (fun i => bump L i ^ 2) L
      simp only [Finset.sum_sub_distrib] at hs
      apply sub_eq_zero.mp
      rw [hs]
      simp [bump]
    rw [Finset.sum_add_distrib, reflect_sum g, ← Finset.sum_mul,
        Finset.sum_add_distrib, hshift] at hh
    unfold total
    linarith

end Lee.Taper

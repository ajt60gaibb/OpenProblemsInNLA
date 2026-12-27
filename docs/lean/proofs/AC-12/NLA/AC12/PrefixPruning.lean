import NLA.AC12.SuffixStep

open Finset

set_option autoImplicit false

namespace NLA.AC12

/-- Bound a partially evaluated affine form for every choice of its remaining signs. -/
theorem abs_signed_completion_le {ι : Type} (remaining : Finset ι) (a : ℤ)
    (coefficient signs : ι → ℤ) (entry : ∀ j ∈ remaining, |signs j| ≤ 1) :
    |a + ∑ j ∈ remaining, coefficient j * signs j| ≤
      |a| + ∑ j ∈ remaining, |coefficient j| := by
  apply (abs_add_le _ _).trans
  apply add_le_add (le_refl _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (entry j hj) (abs_nonneg (coefficient j))

/-- With nonnegative profile weights, a single inequality prunes an entire
subtree of sign assignments before its leaves are enumerated. -/
theorem weighted_tailBound {ι κ : Type} (coordinates : Finset ι) (remaining : Finset κ)
    (weight current : ι → ℤ) (coefficient : ι → κ → ℤ) (signs : κ → ℤ)
    (hw : ∀ i ∈ coordinates, 0 ≤ weight i) (entry : ∀ j ∈ remaining, |signs j| ≤ 1) :
    (∑ i ∈ coordinates, weight i * |current i + ∑ j ∈ remaining, coefficient i j * signs j|) ≤
      ∑ i ∈ coordinates, weight i * (|current i| + ∑ j ∈ remaining, |coefficient i j|) := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (abs_signed_completion_le remaining (current i) _ _ entry) (hw i hi)

end NLA.AC12

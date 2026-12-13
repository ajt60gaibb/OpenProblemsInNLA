import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
A supporting scalar price for a family with one signed constraint.
Testing individual entries and balanced pairs of opposite sign suffices.
-/

set_option autoImplicit false
namespace Lee.Cert

theorem support_price {α : Type} (x g : α → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, x i ≤ t * max (g i) 0)
    (h2 : ∀ i j, 0 < g i → g j < 0 → (-g j) * x i + g i * x j ≤ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ ∀ i, x i ≤ r*g i := by
  let S : Set ℝ := {z | z = 0 ∨ ∃ i, 0 < g i ∧ z = x i / g i}
  have hz : (0 : ℝ) ∈ S := Or.inl rfl
  have hn : S.Nonempty := ⟨0,hz⟩
  have hu : ∀ z ∈ S, z ≤ t := by
    rintro z (rfl | ⟨i,hi,rfl⟩)
    · exact ht
    · exact (div_le_iff₀ hi).mpr (by simpa only [max_eq_left hi.le] using h i)
  have hb : BddAbove S := ⟨t, fun _ => hu _⟩
  refine ⟨sSup S, le_csSup hb hz, csSup_le hn hu, ?_⟩
  intro j
  rcases lt_trichotomy 0 (g j) with hj | hj | hj
  · exact (div_le_iff₀ hj).mp (le_csSup hb (Or.inr ⟨j,hj,rfl⟩))
  · simpa [← hj] using h j
  · apply (le_div_iff_of_neg hj).mp
    apply csSup_le hn
    rintro z (rfl | ⟨i,hi,rfl⟩)
    · rw [le_div_iff_of_neg hj, zero_mul]
      simpa only [max_eq_right hj.le, mul_zero] using h j
    · rw [div_le_iff₀ hi, div_mul_eq_mul_div, le_div_iff_of_neg hj]
      linarith [h2 i j hi hj]

end Lee.Cert

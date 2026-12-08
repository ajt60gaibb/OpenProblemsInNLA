import Mathlib

/-! The six-cluster bound elimination in Liu's base counterexample. -/

namespace NLA.NR02.LiuBase

/-- The nine minimum inequalities, in even-cluster then odd-cluster order. -/
def MinTable (m : Fin 6 → ℝ) : Prop :=
  0 ≤ m 0 + m 1 ∧ 0 ≤ m 0 + m 3 ∧ 0 ≤ m 0 + m 5 ∧
  0 ≤ m 2 + m 1 ∧ -1 ≤ m 2 + m 3 ∧ 0 ≤ m 2 + m 5 ∧
  0 ≤ m 4 + m 1 ∧ -1 ≤ m 4 + m 3 ∧ -1 ≤ m 4 + m 5

/-- Exact elimination of the two triangle coefficients and the signed gauge. -/
theorem minTable_iff (m : Fin 6 → ℝ) : MinTable m ↔
    ∃ α β a : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
      a - m 3 ≤ α ∧ α ≤ m 0 + a ∧ -m 4 - a ≤ β ∧ β ≤ m 1 - a ∧
      -m 2 ≤ a ∧ a ≤ m 5 := by
  constructor
  · rintro ⟨h01, h03, h05, h21, h23, h25, h41, h43, h45⟩
    let a := max (-m 2) (max (-m 0) (-m 4 - 1))
    have h2 : -m 2 ≤ a := le_max_left _ _
    have h0 : -m 0 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
    have h4 : -m 4 - 1 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
    have h5 : a ≤ m 5 := max_le (by linarith only [h25])
      (max_le (by linarith only [h05]) (by linarith only [h45]))
    have h1 : a ≤ m 1 := max_le (by linarith only [h21])
      (max_le (by linarith only [h01]) (by linarith only [h41]))
    have h3 : a ≤ m 3 + 1 := max_le (by linarith only [h23])
      (max_le (by linarith only [h03]) (by linarith only [h43]))
    refine ⟨max 0 (a - m 3), max 0 (-m 4 - a), a, le_max_left _ _, le_max_left _ _, ?_,
      le_max_right _ _, max_le (by linarith only [h0]) (by linarith only [h03]),
      le_max_right _ _, max_le (by linarith only [h1]) (by linarith only [h41]), h2, h5⟩
    rcases le_total 0 (a - m 3) with hp | hp <;> rcases le_total 0 (-m 4 - a) with hq | hq
    · rw [max_eq_right hp, max_eq_right hq]
      linarith only [h43]
    · rw [max_eq_right hp, max_eq_left hq]
      linarith only [h3]
    · rw [max_eq_left hp, max_eq_right hq]
      linarith only [h4]
    · rw [max_eq_left hp, max_eq_left hq]
      norm_num
  · rintro ⟨α, β, a, hα, hβ, hab, h3, h0, h4, h1, h2, h5⟩
    exact ⟨by linarith only [hα, hβ, h0, h1], by linarith only [h3, h0],
      by linarith only [hα, h0, h5], by linarith only [hβ, h1, h2],
      by linarith only [hβ, hab, h3, h2], by linarith only [h2, h5],
      by linarith only [h4, h1], by linarith only [hab, h3, h4],
      by linarith only [hα, hab, h4, h5]⟩

/-- Checking both twins on each side of a cluster pair is equivalent to testing their minima. -/
theorem forall_twins_iff (y z : Bool → ℝ) (b : ℝ) :
    (∀ i j, b ≤ y i + z j) ↔ b ≤ min (y false) (y true) + min (z false) (z true) := by
  constructor
  · intro h
    rcases le_total (y false) (y true) with hy | hy <;>
      rcases le_total (z false) (z true) with hz | hz
    · simpa only [min_eq_left hy, min_eq_left hz] using h false false
    · simpa only [min_eq_left hy, min_eq_right hz] using h false true
    · simpa only [min_eq_right hy, min_eq_left hz] using h true false
    · simpa only [min_eq_right hy, min_eq_right hz] using h true true
  · intro h i j
    exact h.trans (add_le_add (by cases i <;> simp) (by cases j <;> simp))

end NLA.NR02.LiuBase

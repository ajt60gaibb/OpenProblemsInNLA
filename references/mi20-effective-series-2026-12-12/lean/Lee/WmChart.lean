import Lee.WmDefs
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The Möbius chart on a spherical cap. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt

private theorem mob_denom_bound {t : ℂ} {r : ℝ} (hr' : r ≤ 1) (ht : ‖t‖ ≤ r/4) :
    3/4 ≤ ‖1 - t‖ := by
  have h := norm_sub_norm_le (1 : ℂ) t
  rw [norm_one] at h
  linarith

theorem mob_close {a t : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : ‖a‖ = 1)
    (ht : ‖t‖ ≤ r/4) : dist (mob a t) a ≤ r := by
  have hd := mob_denom_bound hr' ht
  have hp : 0 < ‖1 - t‖ := by linarith
  have hne : 1 - t ≠ 0 := norm_pos_iff.mp hp
  have he : mob a t - a = a * (t + t) / (1 - t) := by
    unfold mob
    field_simp
    ring
  rw [dist_eq_norm, he, norm_div, norm_mul, ha, one_mul, div_le_iff₀ hp]
  exact (norm_add_le t t).trans (by nlinarith)

theorem mob_diff {a t : ℂ} {r : ℝ} (hr' : r ≤ 1) (ht : ‖t‖ ≤ r/4) :
    DifferentiableAt ℂ (mob a) t := by
  have hn : 1 - t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (mob_denom_bound hr' ht))
  have hf : DifferentiableAt ℂ (fun u : ℂ => a * (1 + u)) t := by fun_prop
  have hg : DifferentiableAt ℂ (fun u : ℂ => 1 - u) t := by fun_prop
  exact hf.fun_div hg hn

set_option linter.unusedVariables false in
/-- Chart coordinates on the cap. The lower bound on the radius and the
unit norm of the center are included to match the hypotheses for the distance bound. -/
theorem mob_chart {z : V} {a b : ℂ} {r : ℝ} (hz : ballWeight z = 1)
    (hr : 0 < r) (hr' : r ≤ 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖z.2‖ ≤ (r/4) * ‖z.1‖) :
    (center a (diag b z)).1 ≠ 0 ∧
    (center a (diag b z)).2 / (center a (diag b z)).1 = mob a (b * (z.2/z.1)) ∧
    ‖z.2/z.1‖ ≤ r/4 := by
  have hz1 : z.1 ≠ 0 := by
    intro he
    rw [he, norm_zero, mul_zero] at hc
    have hz2 : z.2 = 0 := norm_eq_zero.mp (le_antisymm hc (norm_nonneg _))
    simp [ballWeight, he, hz2] at hz
  have hp : 0 < ‖z.1‖ := norm_pos_iff.mpr hz1
  have ht : ‖z.2/z.1‖ ≤ r/4 := by
    rw [norm_div]
    exact (div_le_iff₀ hp).mpr hc
  have hlt : ‖b * z.2‖ < ‖z.1‖ := by
    rw [norm_mul, hb, one_mul]
    exact hc.trans_lt (mul_lt_of_lt_one_left hp (by linarith))
  have hd : z.1 - b * z.2 ≠ 0 :=
    sub_ne_zero.mpr (fun he => (ne_of_lt hlt) (congrArg norm he.symm))
  have hu : 1 - b * (z.2 / z.1) ≠ 0 := by
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/4)
    apply mob_denom_bound hr'
    rwa [norm_mul, hb, one_mul]
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
  refine ⟨div_ne_zero hd hs, ?_, ht⟩
  simp only [center, diag, mob]
  field_simp

end Lee.Phase.Wt

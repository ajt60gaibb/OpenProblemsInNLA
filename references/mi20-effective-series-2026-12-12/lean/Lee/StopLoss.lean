import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The positive-part comparison on neutral blocks implies the corresponding
trace power inequality by integration over a common bounded interval.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Neutral

open MeasureTheory Set intervalIntegral

private def hinge (p x t : ℝ) : ℝ := t ^ (p-2) * max (x-t) 0

private theorem hinge_int {p : ℝ} (hp : 1 < p) (x l r : ℝ) :
    IntervalIntegrable (hinge p x) volume l r :=
  (intervalIntegrable_rpow' (show -1 < p-2 by linarith)).mul_continuousOn
    (show Continuous (fun t => max (x-t) 0) by fun_prop).continuousOn

private theorem hinge_identity {p x r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (hx : x ≤ r) :
    (∫ t in (0:ℝ)..r, hinge p x t) = (max x 0)^p / (p * (p-1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p-1 := sub_pos.mpr hp
  have ht {l : ℝ} (hl : l ≤ r) (hxl : x ≤ l) :
      (∫ t in l..r, hinge p x t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := l) (b := r) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    intro t h
    simp [hinge, max_eq_right (sub_nonpos.mpr (hxl.trans h.1))]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [ht hr hx0, max_eq_right hx0, Real.zero_rpow hp0.ne', zero_div]
  rw [← integral_add_adjacent_intervals (hinge_int hp x 0 x) (hinge_int hp x x r),
      ht hx le_rfl, add_zero, max_eq_left hx0.le]
  have h2 : -1 < p - 2 := by linarith
  have h1 : -1 < p - 1 := by linarith
  have h21 : p - 2 + 1 = p - 1 := by ring
  have hh : EqOn (hinge p x) (fun t => x * t ^ (p-2) - t ^ (p-1)) (uIcc 0 x) := by
    rw [uIcc_of_le hx0.le]
    intro t ht
    have he : t ^ (p-1) = t ^ (p-2) * t := by
      by_cases hz : t = 0
      · rw [hz, Real.zero_rpow hp1.ne', mul_zero]
      rw [← Real.rpow_add_one hz, h21]
    simp only [hinge, max_eq_left (sub_nonneg.mpr ht.2), he]
    ring
  rw [intervalIntegral.integral_congr hh,
      intervalIntegral.integral_sub ((intervalIntegrable_rpow' h2).const_mul x)
         (intervalIntegrable_rpow' h1),
      intervalIntegral.integral_const_mul, integral_rpow (.inl h2), integral_rpow (.inl h1),
      h21, sub_add_cancel, Real.zero_rpow hp1.ne', Real.zero_rpow hp0.ne',
      sub_zero, sub_zero, Real.rpow_sub_one hx0.ne']
  field_simp
  ring

private theorem sum_identity {ι : Type} [Fintype ι] (a : ι → ℝ) {p r : ℝ}
    (hp : 1 < p) (hr : 0 ≤ r) (ha : ∀ i, a i ≤ r) :
    (∫ t in (0:ℝ)..r, ∑ i, hinge p (a i) t) = (∑ i, (max (a i) 0)^p) / (p * (p-1)) := by
  rw [intervalIntegral.integral_finsetSum (f := fun i => hinge p (a i))
        (fun i _ => hinge_int hp (a i) 0 r), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => hinge_identity hp hr (ha i)

theorem powers {ι : Type} [Fintype ι] (a : ι → ℝ) {b p : ℝ} (hb : 0 < b) (hp : 1 < p)
    (h : ∀ t : ℝ, 0 ≤ t → (∑ i, max (a i - b*t) 0) ≤ ∑ i, max (-a i - t) 0) :
    (∑ i, (max (a i) 0)^p) ≤ b^(p-1) * ∑ i, (max (-a i) 0)^p := by
  let r := ∑ i, (|a i / b| + |a i|)
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => by positivity
  have hi (i : ι) : |a i / b| + |a i| ≤ r :=
    Finset.single_le_sum (f := fun i => |a i / b| + |a i|)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  have ha (i : ι) : a i / b ≤ r :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hi i))
  have hn (i : ι) : -a i ≤ r :=
    (neg_le_abs _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hi i))
  have hi' (c : ι → ℝ) : IntervalIntegrable (fun t => ∑ i, hinge p (c i) t) volume 0 r := by
    have he : (fun t => ∑ i, hinge p (c i) t) = ∑ i, hinge p (c i) := by
      funext t
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hinge_int hp (c i) 0 r)
  have hmax (i : ι) (t : ℝ) : b * max (a i / b - t) 0 = max (a i - b*t) 0 := by
    rw [mul_max_of_nonneg _ _ hb.le, mul_sub, mul_div_cancel₀ _ hb.ne', mul_zero]
  have hle : b * (∫ t in (0:ℝ)..r, ∑ i, hinge p (a i / b) t)
      ≤ (∫ t in (0:ℝ)..r, ∑ i, hinge p (-a i) t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hr ((hi' (fun i => a i / b)).const_mul b)
      (hi' (fun i => -a i))
    intro t ht
    simp only [hinge, ← Finset.mul_sum]
    rw [mul_left_comm, Finset.mul_sum _ _ b, Finset.sum_congr rfl (fun i _ => hmax i t)]
    exact mul_le_mul_of_nonneg_left (h t ht.1) (Real.rpow_nonneg ht.1 _)
  rw [sum_identity _ hp hr ha, sum_identity _ hp hr hn, ← mul_div_assoc] at hle
  have hd : 0 < p * (p-1) := mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have hl := (div_le_div_iff_of_pos_right hd).mp hle
  calc
    _ = b^(p-1) * (b * ∑ i, (max (a i / b) 0)^p) := by
      rw [← mul_assoc, ← Real.rpow_add_one hb.ne', sub_add_cancel, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have ht := hmax i 0
      rw [mul_zero, sub_zero, sub_zero] at ht
      rw [← Real.mul_rpow hb.le (le_max_right _ _), ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hb.le _)

end Lee.Neutral

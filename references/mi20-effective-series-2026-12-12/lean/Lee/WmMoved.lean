import Lee.WmChart
import Lee.WmMean

/-!
Square submean on a pair of projective charts. The radius assumption keeps
every point of the two closed disks inside the differentiability domain.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Metric Real

private theorem rot_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r/4) (t : ℝ) :
    ‖circleMap 0 1 t * z‖ ≤ r/4 := by
  rwa [norm_mul, norm_circleMap_zero, abs_one, one_mul]

variable (f : ℂ → ℂ → ℂ) {a b u v : ℂ} {r : ℝ}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hr : 0 < r) (hr' : r ≤ 1) (hu : ‖u‖ ≤ r/4) (hv : ‖v‖ ≤ r/4)
    (hf : ∀ x y, dist x a ≤ r → dist y b ≤ r →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => f p.1 p.2) (x,y))
include ha hb hr hr' hu hv hf

private theorem moved_cont_aux :
    Continuous (fun p : ℝ × ℝ =>
      f (mob a (circleMap 0 1 p.1 * u)) (mob b (circleMap 0 1 p.2 * v))) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : ContinuousAt (fun t : ℝ × ℝ => mob a (circleMap 0 1 t.1 * u)) p :=
    (mob_diff (a := a) hr' (rot_bound hu p.1)).continuousAt.comp (f := fun t : ℝ × ℝ =>
      circleMap 0 1 t.1 * u) (by fun_prop)
  have hd : ContinuousAt (fun t : ℝ × ℝ => mob b (circleMap 0 1 t.2 * v)) p :=
    (mob_diff (a := b) hr' (rot_bound hv p.2)).continuousAt.comp (f := fun t : ℝ × ℝ =>
      circleMap 0 1 t.2 * v) (by fun_prop)
  exact (hf _ _ (mob_close hr hr' ha (rot_bound hu p.1))
    (mob_close hr hr' hb (rot_bound hv p.2))).continuousAt.comp (f := fun t : ℝ × ℝ =>
      (mob a (circleMap 0 1 t.1 * u), mob b (circleMap 0 1 t.2 * v))) (hc.prodMk_nhds hd)

theorem moved_cont :
    Continuous (fun p : ℝ × ℝ =>
      ‖f (mob a (circleMap 0 1 p.1 * u)) (mob b (circleMap 0 1 p.2 * v))‖^2) :=
  (moved_cont_aux f ha hb hr hr' hu hv hf).norm.pow 2

theorem moved_mean :
    (2*π)^2 * ‖f a b‖^2 ≤ ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π,
      ‖f (mob a (circleMap 0 1 t * u)) (mob b (circleMap 0 1 s * v))‖^2 := by
  let g := fun x y => f (mob a x) (mob b y)
  have hx (y : ℂ) (hy : ‖y‖ ≤ ‖v‖) :
      DifferentiableOn ℂ (fun z => g z y) (closedBall 0 ‖u‖) := by
    intro x h
    rw [mem_closedBall, dist_zero_right] at h
    have hfx := hf _ _ (mob_close hr hr' ha (h.trans hu)) (mob_close hr hr' hb (hy.trans hv))
    exact (hfx.comp x (f := fun t => (mob a t, mob b y))
      ((mob_diff (a := a) hr' (h.trans hu)).prodMk (differentiableAt_const _))).differentiableWithinAt
  have hy : DifferentiableOn ℂ (g 0) (closedBall 0 ‖v‖) := by
    intro y h
    rw [mem_closedBall, dist_zero_right] at h
    have h0 : ‖(0:ℂ)‖ ≤ r/4 := by rw [norm_zero]; positivity
    have hfy := hf _ _ (mob_close hr hr' ha h0) (mob_close hr hr' hb (h.trans hv))
    exact (hfy.comp y (f := fun t => (mob a 0, mob b t))
      ((differentiableAt_const _).prodMk (mob_diff (a := b) hr' (h.trans hv)))).differentiableWithinAt
  have he : g 0 0 = f a b := by simp [g,mob]
  rw [← he]
  exact two_mean g (u := u) (v := v) hx hy (moved_cont_aux f ha hb hr hr' hu hv hf)

end Lee.Phase.Wt

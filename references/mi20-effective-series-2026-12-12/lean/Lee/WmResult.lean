import Lee.WmAverage
import Lee.WmMoved
import Lee.WmSphere
import Lee.WmMass

/-!
A quantitative local submean inequality for the product of two unit spheres.
Every point in a fixed product of caps generates two circles in centered
projective charts. Their average dominates the value at the center. Rotation
invariance then removes the averaging from the upper bound.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Set Real

private theorem angular_cont (R : ℝ → ℝ → X → X)
    (hc : Continuous (fun p : ℝ × ℝ × X => R p.1 p.2.1 p.2.2))
    (hr : ∀ t u z, z ∈ U → R t u z ∈ U)
    (g : X → ℝ) (hg : ContinuousOn g U) (z : X) (hz : z ∈ U) :
    Continuous (fun p : ℝ × ℝ => g (R p.1 p.2 z)) := by
  have hc' : Continuous (fun p : ℝ × ℝ => (p.1,p.2,z)) := by fun_prop
  have h₀ := hc.comp hc'
  have h₁ := hg.comp_continuous h₀ (fun p => hr p.1 p.2 z hz)
  exact h₁

private theorem chart_cmp (f : ℂ → ℂ → ℂ) (g : X → ℝ) {a b : ℂ} {r : ℝ}
    (hc : ∀ z ∈ U, z.1.1 ≠ 0 → z.2.1 ≠ 0 → dist (z.1.2/z.1.1) a ≤ r →
      dist (z.2.2/z.2.1) b ≤ r → ‖f (z.1.2/z.1.1) (z.2.2/z.2.1)‖^2 ≤ g z)
    (z : X) (hz : z ∈ U) (x y : ℂ)
    (hx : z.1.1 ≠ 0) (hy : z.2.1 ≠ 0)
    (ex : z.1.2/z.1.1 = x) (ey : z.2.2/z.2.1 = y)
    (dx : dist x a ≤ r) (dy : dist y b ≤ r) :
    ‖f x y‖^2 ≤ g z := by
  have he := hc _ hz hx hy
  rw [ex,ey] at he
  exact he dx dy

private theorem angular_mono₂ (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (h : ∀ t s, f t s ≤ g t s) :
    (∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π, f t s) ≤
      ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π, g t s :=
  by
    have hc (w : ℝ → ℝ → ℝ) (hw : Continuous (fun p : ℝ × ℝ => w p.1 p.2)) :
        Continuous (fun x => ∫ t in (0:ℝ)..2*π, w x t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=w) (μ:=volume) hw 0 (2*π)
    have h₀ : (0:ℝ) ≤ 2*π := by positivity
    apply intervalIntegral.integral_mono_on h₀ ((hc f hf).intervalIntegrable _ _)
      ((hc g hg).intervalIntegrable _ _)
    intro t _
    have hf' : Continuous (f t) := hf.comp (show Continuous (fun s : ℝ => (t,s)) by fun_prop)
    have hg' : Continuous (g t) := hg.comp (show Continuous (fun s : ℝ => (t,s)) by fun_prop)
    exact intervalIntegral.integral_mono_on h₀ (hf'.intervalIntegrable _ _)
      (hg'.intervalIntegrable _ _) (fun s _ => h t s)

private theorem cap_submean (f : ℂ → ℂ → ℂ) (g : X → ℝ) {a b : ℂ} {r : ℝ}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hr : 0 < r) (hr' : r ≤ 1)
    (hf : ∀ x y, dist x a ≤ r → dist y b ≤ r →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => f p.1 p.2) (x,y))
    (hg : ContinuousOn g U)
    (hc : ∀ z ∈ U, z.1.1 ≠ 0 → z.2.1 ≠ 0 → dist (z.1.2/z.1.1) a ≤ r →
      dist (z.2.2/z.2.1) b ≤ r → ‖f (z.1.2/z.1.1) (z.2.2/z.2.1)‖^2 ≤ g z)
    (z : X) (hz : z ∈ U)
    (hx : ‖z.1.2‖ ≤ r/4 * ‖z.1.1‖) (hy : ‖z.2.2‖ ≤ r/4 * ‖z.2.1‖) :
    (2*π)^2 * ‖f a b‖^2 ≤ ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π,
      g (sweep a b t s z) := by
  have ht (t : ℝ) : ‖circleMap 0 1 t‖ = 1 := by rw [norm_circleMap_zero, abs_one]
  have hx' (t : ℝ) := mob_chart (z:=z.1) hz.1 hr hr' ha (ht t) hx
  have hy' (t : ℝ) := mob_chart (z:=z.2) hz.2 hr hr' hb (ht t) hy
  have hu := (hx' 0).2.2
  have hv := (hy' 0).2.2
  have hgs := angular_cont (sweep a b) (sweep_cont a b) (sweep_mem ha hb) g hg z hz
  refine (moved_mean f ha hb hr hr' hu hv hf).trans
    (angular_mono₂ (fun t s => ‖f (mob a (circleMap 0 1 t * (z.1.2/z.1.1))) (mob b (circleMap 0 1 s * (z.2.2/z.2.1)))‖^2)
      (fun t s => g (sweep a b t s z))
      (moved_cont f ha hb hr hr' hu hv hf) hgs ?_)
  intro t s
  have hu' : ‖circleMap 0 1 t * (z.1.2/z.1.1)‖ ≤ r/4 := by
    rw [norm_mul, ht, one_mul]
    exact hu
  have hv' : ‖circleMap 0 1 s * (z.2.2/z.2.1)‖ ≤ r/4 := by
    rw [norm_mul, ht, one_mul]
    exact hv
  exact chart_cmp f g hc (sweep a b t s z) (sweep_mem ha hb t s z hz)
    (mob a (circleMap 0 1 t * (z.1.2/z.1.1))) (mob b (circleMap 0 1 s * (z.2.2/z.2.1)))
    (hx' t).1 (hy' s).1 (hx' t).2.1 (hy' s).2.1
    (mob_close hr hr' ha hu') (mob_close hr hr' hb hv')

/-- The submean estimate with an explicit cost for a radius-r bidisk. -/
theorem torus_bound (f : ℂ → ℂ → ℂ) (g : X → ℝ) {a b : ℂ} {r : ℝ}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hr : 0 < r) (hr' : r ≤ 1)
    (hf : ∀ x y, dist x a ≤ r → dist y b ≤ r →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => f p.1 p.2) (x,y))
    (hg : ContinuousOn g U) (hn : ∀ z ∈ U, 0 ≤ g z)
    (hc : ∀ z ∈ U, z.1.1 ≠ 0 → z.2.1 ≠ 0 → dist (z.1.2/z.1.1) a ≤ r →
      dist (z.2.2/z.2.1) b ≤ r → ‖f (z.1.2/z.1.1) (z.2.2/z.2.1)‖^2 ≤ g z) :
    (r/64)^8 * ‖f a b‖^2 ≤ ∫ z, g z ∂spherePair := by
  let C := {z : V | ‖z.2‖ ≤ r/4 * ‖z.1‖}
  have hm : MeasurableSet (C ×ˢ C) := (cap_meas _).prod (cap_meas _)
  have hmass : (r/64)^8 ≤ spherePair.real (C ×ˢ C) := by
    rw [show r/64 = r/4/16 by ring]
    exact cap_mass_prod (by positivity) (by linarith)
  have hR := sweep_pres ha hb
  have hS := sweep_mem ha hb
  have hi := rot_average_int spherePair U compact_U spherePair_mem (sweep a b)
    (sweep_cont a b) hR hS g hg
  have he := rot_average spherePair U compact_U spherePair_mem (sweep a b)
    (sweep_cont a b) hR hS g hg
  have hpi : (0:ℝ) < 2*π := by positivity
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hpi)).mp
  rw [← he, mul_left_comm]
  refine (mul_le_mul_of_nonneg_right hmass (by positivity)).trans ?_
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
  apply integral_mono_ae ((integrable_const _).indicator hm) hi
  filter_upwards [spherePair_mem] with z hz
  by_cases h : z ∈ C ×ˢ C
  · rw [indicator_of_mem h]
    exact cap_submean f g ha hb hr hr' hf hg hc z hz h.1 h.2
  · rw [indicator_of_notMem h]
    exact intervalIntegral.integral_nonneg hpi.le fun t _ =>
      intervalIntegral.integral_nonneg hpi.le fun s _ => hn _ (hS t s z hz)

end Lee.Phase.Wt

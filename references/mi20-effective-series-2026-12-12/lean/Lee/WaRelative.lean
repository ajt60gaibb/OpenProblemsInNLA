import Lee.WaChart
import Lee.WaNumeric
import Lee.WmResult

/-!
Relative control on the torus. Inside the affine patch, the quotient of
the polynomial error by the root has the same value after homogenization.
The upper bound on the weight converts the weighted square error into a
majorant for this quotient. The submean estimate then gives a pointwise
relative error strictly below one.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory

variable {H : ℕ}

private theorem relative_scalar (a b : ℂ) (ha : a ≠ 0) (t : ℝ)
    (ht : Real.exp t ≤ 1000 * ‖a‖^2) :
    ‖(a-b)/a‖^2 ≤ 1000 * (Real.exp (-1*t) * ‖a-b‖^2) := by
  have hn := norm_pos_iff.mpr ha
  have he : 0 < Real.exp t := Real.exp_pos _
  rw [norm_div, div_pow, neg_one_mul, Real.exp_neg]
  calc
    _ = ‖a-b‖^2 * (1 / ‖a‖^2) := by ring
    _ ≤ ‖a-b‖^2 * (1000 / Real.exp t) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rwa [div_le_div_iff₀ (by positivity) he, one_mul]
    _ = _ := by ring

private theorem close_chart {a x : ℂ} {r : ℝ} (ha : ‖a‖=1) (hx : dist x a ≤ r) :
    ‖x‖ ≤ 1 + r := by
  rw [← ha, add_comm]
  exact (norm_le_norm_sub_add x a).trans (add_le_add_left (by rwa [← dist_eq_norm]) _)

private def relFn {n : ℕ} (f : ℂ × ℂ → ℂ) (G : Coeff n) (x y : ℂ) :=
  (f (x,y) - torus G x y) / f (x,y)

private theorem relative_chart {n : ℕ} {u : F} {f : ℂ × ℂ → ℂ} {G : Coeff n} {z : X}
    (hb : base z ≠ 0) (hf : f (chart z) ≠ 0) (hu : u z = liftFn n f z)
    (t : ℝ) (ht : Real.exp t ≤ 1000 * ‖liftFn n f z‖^2) :
    ‖relFn f G (chart z).1 (chart z).2‖^2 ≤
      1000 * (Real.exp (-1*t) * ‖(u - homog G) z‖^2) := by
  have hfn : liftFn n f z ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) hf
  have he : relFn f G (chart z).1 (chart z).2 =
      (liftFn n f z - homog G z) / liftFn n f z := by
    rw [homog_eq G z hb, liftFn, ← mul_sub, mul_div_mul_left _ _ (pow_ne_zero _ hb)]
    rfl
  rw [he, Pi.sub_apply, hu]
  exact relative_scalar _ _ hfn t ht

theorem relative (hH : 4 ≤ H) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ClosedBi H)) (hnz : ∀ z ∈ ClosedBi H, f z ≠ 0)
    {ψ : X → ℝ} (hc : ContinuousOn ψ U)
    (hupp : ∀ z ∈ U, base z ≠ 0 → ‖(chart z).1‖ ≤ 1 + 1/(k H : ℝ) →
      ‖(chart z).2‖ ≤ 1 + 1/(k H : ℝ) → Real.exp (ψ z) ≤ 1000 * ‖liftFn (deg H) f z‖^2)
    {u : F} (hu : Smooth u) (hu' : ∀ z ∈ U, innerPatch H z → u z = liftFn (deg H) f z)
    (G : Coeff (deg H)) (herr : 1000 * Sq spherePair ψ 1 (u - homog G) < (1 / (k H:ℝ) / 64)^8) :
    ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖torus G x y - f (x,y)‖ < ‖f (x,y)‖ := by
  intro a b ha hb
  let r := 1 / (k H:ℝ)
  let g : X → ℝ := fun z => 1000 * (Real.exp (-1*ψ z) * ‖(u - homog G) z‖^2)
  obtain ⟨hr,hrp,hp⟩ := radius_small hH
  have hr' : r ≤ 1 := hrp.trans hp
  have hsmall : 1 + r ≤ 1 + pad H := by unfold r; linarith
  have hR : 1 + r ≤ R H := by unfold R; linarith [pad_pos hH]
  have hlocal (x y : ℂ) (hx : dist x a ≤ r) (hy : dist y b ≤ r) : (x,y) ∈ ClosedBi H :=
    ⟨(close_chart ha hx).trans hR, (close_chart hb hy).trans hR⟩
  have hd (x y : ℂ) (hx : dist x a ≤ r) (hy : dist y b ≤ r) :
      DifferentiableAt ℂ (fun p : ℂ × ℂ => relFn f G p.1 p.2) (x,y) := by
    have hm := hlocal x y hx hy
    have hdf := (hf _ hm).differentiableAt
    simp only [relFn, div_eq_mul_inv]
    exact (hdf.sub ((torus_diff G) (x,y))).mul (hdf.inv (hnz _ hm))
  have hc' : ContinuousOn u U := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  have hg : ContinuousOn g U :=
    continuousOn_const.mul ((continuousOn_const.mul hc).rexp.mul
      ((hc'.sub (homog_cts G).continuousOn).norm.pow 2))
  have hg' (z : X) (_ : z ∈ U) : 0 ≤ g z := by unfold g; positivity
  have hmajor (z : X) (hz : z ∈ U) (hl : z.1.1 ≠ 0) (hm : z.2.1 ≠ 0)
      (hx : dist (z.1.2/z.1.1) a ≤ r) (hy : dist (z.2.2/z.2.1) b ≤ r) :
      ‖relFn f G (z.1.2/z.1.1) (z.2.2/z.2.1)‖^2 ≤ g z := by
    have h₁ := close_chart ha hx
    have h₂ := close_chart hb hy
    have hbase : base z ≠ 0 := mul_ne_zero hl hm
    have hi : innerPatch H z := ⟨hbase,h₁.trans hsmall,h₂.trans hsmall⟩
    exact relative_chart (G := G) hbase (hnz _ (hlocal _ _ hx hy)) (hu' _ hz hi) (ψ z)
      (hupp _ hz hbase h₁ h₂)
  have hint : (∫ z, g z ∂spherePair) = 1000 * Sq spherePair ψ 1 (u - homog G) := by
    unfold Sq g
    rw [integral_const_mul]
  have hsub := torus_bound (relFn f G) g ha hb hr hr' hd hg hg' hmajor
  rw [hint] at hsub
  have hsq : ‖relFn f G a b‖^2 < 1 := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (r/64)^8 by positivity)
    rw [mul_one]
    exact hsub.trans_lt herr
  have hratio : ‖relFn f G a b‖ < 1 := by nlinarith
  have hmem := hlocal a b (by simpa only [dist_self] using hr.le) (by simpa only [dist_self] using hr.le)
  rw [relFn, norm_div, div_lt_one (norm_pos_iff.mpr (hnz _ hmem)), norm_sub_rev] at hratio
  exact hratio

end Lee.Phase.Wt

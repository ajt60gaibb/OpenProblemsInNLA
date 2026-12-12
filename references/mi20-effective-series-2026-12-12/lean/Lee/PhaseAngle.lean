import Lee.PhaseDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Scalar phase bounds for the regularized determinant on the two-torus.
The complex argument is continuous on the upper closed half-plane away
from the origin, including at a negative real endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Real

section
variable {w : ℂ} {H : ℝ}

private theorem phase_left_bound (hi : 0 ≤ w.im) (hr : 0 < w.re) :
    w.arg / π ≤ w.im / ‖w‖ := by
  have ha := Complex.arg_nonneg_iff.mpr hi
  have hb := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hr.le)
  calc
    _ ≤ 2 / π * w.arg := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    _ ≤ _ := (Real.mul_le_sin ha hb).trans_eq (Complex.sin_arg w)

private theorem phase_right_bound (hi : 0 ≤ w.im) (hr : w.re < 0) :
    1 - w.arg / π ≤ w.im / ‖w‖ := by
  have ha := sub_nonneg.mpr (Complex.arg_le_pi w)
  have hb : π / 2 ≤ w.arg := by
    refine le_of_not_ge ?_
    intro h
    rcases Complex.arg_le_pi_div_two_iff.mp h with h | h
    · exact hr.not_ge h
    · exact h.not_ge hi
  have hh := Real.mul_le_sin ha (by linarith : π - w.arg ≤ π / 2)
  rw [Real.sin_pi_sub, Complex.sin_arg] at hh
  calc
    _ = (π - w.arg) / π := by rw [sub_div, div_self Real.pi_pos.ne']
    _ ≤ 2 / π * (π - w.arg) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    _ ≤ _ := hh

private theorem phase_im_bound (hH : 0 < H) (hr : 1/(4*H) ≤ |w.re|)
    (hi : w.im ≤ 1/(32*H^2)) : w.im / ‖w‖ ≤ 1/(8*H) := by
  have hn := hr.trans (Complex.abs_re_le_norm w)
  have hw : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hn
  rw [div_le_iff₀ hw]
  calc
    _ ≤ 1/(32*H^2) := hi
    _ = 1/(8*H) * (1/(4*H)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

private theorem phase_perturbation {r : ℝ} (hH : 4 ≤ H) (hr : 1-r = 1/(64*H^2)) :
    3/4 ≤ r ∧ r < 1 ∧ (1-r)^2 ≤ 1/(8*H) ∧ (1-r^2) ≤ 1/(32*H^2) := by
  have hp : 0 < H := by linarith
  have hd : 0 < 1-r := hr ▸ (by positivity : 0 < 1/(64*H^2))
  have h₁ : 1-r ≤ 1/4 := by
    rw [hr]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h₂ : 1-r ≤ 1/(8*H) := by
    rw [hr]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · nlinarith
  · calc
      _ ≤ 2*(1-r) := by nlinarith [sq_nonneg (1-r)]
      _ = _ := by rw [hr]; ring

private theorem phase_signed_part {r x s : ℝ} (hH : 4 ≤ H) (hr : 1-r = 1/(64*H^2))
    (hs : -1 ≤ s) (hx : 1/H ≤ x) : 1/(4*H) ≤ r*x/2 + (1-r)^2*s := by
  have hp : 0 < H := by linarith
  obtain ⟨h₁, -, h₂, -⟩ := phase_perturbation hH hr
  have h₃ := mul_le_mul h₁ hx (by positivity) (by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hs (sq_nonneg (1-r))
  calc
    _ = (3/4)*(1/H)/2 - 1/(8*H) := by ring
    _ ≤ _ := by linarith only [h₂,h₃,h₄]

private theorem phase_error {r u θ : ℝ} (hH : 4 ≤ H) (hr : 1-r = 1/(64*H^2))
    (hre : w.re = (1+r^2) * Real.cos θ - r*u/2)
    (him : w.im = (1-r^2) * Real.sin θ) (ht : θ ∈ Set.Icc (0:ℝ) π)
    (hg : 1/H ≤ |4*Real.cos θ-u|) :
    |w.arg / π - (if 4*Real.cos θ < u then 1 else 0)| ≤ 1/(8*H) := by
  have hp : 0 < H := by linarith
  obtain ⟨hl,hu,-,hm⟩ := phase_perturbation hH hr
  have hs : 0 ≤ 1-r^2 := by nlinarith
  have hi : 0 ≤ w.im := by
    rw [him]
    exact mul_nonneg hs (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  have hi' : w.im ≤ 1/(32*H^2) := by
    rw [him]
    exact (mul_le_of_le_one_right hs (Real.sin_le_one _)).trans hm
  have h : w.re = r*(4*Real.cos θ-u)/2 + (1-r)^2*Real.cos θ := by rw [hre]; ring
  rcases le_abs.mp hg with h₀ | h₀
  · have hd : 0 < 4*Real.cos θ-u := lt_of_lt_of_le (by positivity) h₀
    have hh : 1/(4*H) ≤ w.re := h.symm ▸ phase_signed_part hH hr (Real.neg_one_le_cos θ) h₀
    rw [ite_eq_right (by linarith : ¬4*Real.cos θ < u), sub_zero,
      abs_of_nonneg (div_nonneg (Complex.arg_nonneg_iff.mpr hi) Real.pi_pos.le)]
    exact (phase_left_bound hi (lt_of_lt_of_le (by positivity) hh)).trans
      (phase_im_bound hp (hh.trans (le_abs_self _)) hi')
  · have hd : 0 < -(4*Real.cos θ-u) := lt_of_lt_of_le (by positivity) h₀
    have hh : 1/(4*H) ≤ -w.re := by
      have hh' := phase_signed_part hH hr (show -1 ≤ -Real.cos θ by linarith [Real.cos_le_one θ]) h₀
      linarith only [h,hh']
    have hh' : w.re < 0 := neg_pos.mp (lt_of_lt_of_le (by positivity) hh)
    have hπ : w.arg / π ≤ 1 := (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi _)
    rw [ite_eq_left (by linarith : 4*Real.cos θ < u), abs_of_nonpos (sub_nonpos.mpr hπ), neg_sub]
    exact (phase_right_bound hi hh').trans (phase_im_bound hp (hh.trans (neg_le_abs _)) hi')

end

variable {H : ℕ} {x θ : ℝ}

theorem bracket_re (H : ℕ) (x θ : ℝ) :
    (bracket H x θ).re = (1 + rad H ^ 2) * Real.cos θ - rad H * x / 2 := by
  simp only [bracket, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

theorem bracket_im (H : ℕ) (x θ : ℝ) :
    (bracket H x θ).im = (1 - rad H ^ 2) * Real.sin θ := by
  simp only [bracket, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

private theorem rad_formula (H : ℕ) : 1 - rad H = 1/(64*(H:ℝ)^2) := by
  unfold rad
  ring

private theorem rad_bounds (hH : 4 ≤ H) : 0 < rad H ∧ rad H < 1 ∧ 0 < 1 - rad H^2 := by
  obtain ⟨hl,hu,-,-⟩ := phase_perturbation (by exact_mod_cast hH : (4:ℝ) ≤ H) (rad_formula H)
  exact ⟨by linarith, hu, by nlinarith⟩

private theorem bracket_start (hH : 4 ≤ H) (hx : |x| ≤ 2) :
    0 < (bracket H x 0).re := by
  obtain ⟨hl, hu, -⟩ := rad_bounds hH
  rw [bracket_re, Real.cos_zero]
  nlinarith [(abs_le.mp hx).2]

private theorem bracket_end (hH : 4 ≤ H) (hx : |x| ≤ 2) :
    (bracket H x π).re < 0 := by
  obtain ⟨hl, hu, -⟩ := rad_bounds hH
  rw [bracket_re, Real.cos_pi]
  nlinarith [(abs_le.mp hx).1]

private theorem bracket_hi (hH : 4 ≤ H) (x : ℝ) (ht : θ ∈ Set.Icc (0:ℝ) π) :
    0 ≤ (bracket H x θ).im := by
  rw [bracket_im]
  exact mul_nonneg (rad_bounds hH).2.2.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

private theorem bracket_interior (hH : 4 ≤ H) (x : ℝ) (ht : θ ∈ Set.Ioo (0:ℝ) π) :
    0 < (bracket H x θ).im := by
  rw [bracket_im]
  exact mul_pos (rad_bounds hH).2.2 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)

theorem bracket_ne (hH : 4 ≤ H) (hx : |x| ≤ 2) (ht : θ ∈ Set.Icc (0:ℝ) π) :
    bracket H x θ ≠ 0 := by
  intro he
  rcases ht.1.eq_or_lt with h | h
  · subst θ
    simpa [he] using bracket_start hH hx
  rcases ht.2.eq_or_lt with h' | h'
  · subst θ
    simpa [he] using bracket_end hH hx
  simpa [he] using bracket_interior hH x (show θ ∈ Set.Ioo (0:ℝ) π from ⟨h,h'⟩)

/-- The lifted angle is continuous on the closed semicircle and approximates
the strict eigenvalue threshold away from the boundary layer. -/
theorem phaseAngle (hH : 4 ≤ H) (hx : |x| ≤ 2) :
    ContinuousOn (beta H x) (Set.Icc 0 π) ∧ beta H x 0 = 0 ∧ beta H x π = π ∧
    (∀ θ ∈ Set.Icc (0:ℝ) π, 0 ≤ beta H x θ ∧ beta H x θ ≤ π ∧
      (|4*Real.cos θ - x| ≥ 1/(H:ℝ) →
        |beta H x θ / π - (if 4*Real.cos θ < x then 1 else 0)| ≤ 1/(8*(H:ℝ)))) := by
  have hc : Continuous (bracket H x) := by unfold bracket; fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · have hq : ContinuousOn (fun t => (bracket H x t).re / ‖bracket H x t‖)
        (Set.Icc 0 π) :=
      (Complex.continuous_re.comp hc).continuousOn.div hc.norm.continuousOn
        fun _ ht => norm_ne_zero_iff.mpr (bracket_ne hH hx ht)
    refine (Real.continuous_arccos.comp_continuousOn hq).congr ?_
    intro t ht
    exact Complex.arg_of_im_nonneg_of_ne_zero (bracket_hi hH x ht) (bracket_ne hH hx ht)
  · exact Complex.arg_eq_zero_iff.mpr ⟨(bracket_start hH hx).le, by simp [bracket_im]⟩
  · exact Complex.arg_eq_pi_iff.mpr ⟨bracket_end hH hx, by simp [bracket_im]⟩
  · intro t ht
    exact ⟨Complex.arg_nonneg_iff.mpr (bracket_hi hH x ht), Complex.arg_le_pi _,
      phase_error (by exact_mod_cast hH : (4:ℝ) ≤ H) (rad_formula H)
        (bracket_re H x t) (bracket_im H x t) ht⟩

private theorem arg_compare {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im)
    (hw' : w ≠ 0) (hc : 0 ≤ z.re * w.im - z.im * w.re) : z.arg ≤ w.arg := by
  by_contra! h
  have hz' : z ≠ 0 := by intro he; simp [he] at hz
  have hb : z.arg - w.arg < π :=
    (sub_le_self _ (Complex.arg_nonneg_iff.mpr hw)).trans_lt
      (Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne'))
  have ha := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) hb
  have hv := mul_pos (mul_pos (norm_pos_iff.mpr hz') (norm_pos_iff.mpr hw')) ha
  have he : ‖z‖ * ‖w‖ * Real.sin (z.arg - w.arg) = z.im * w.re - z.re * w.im := by
    rw [Real.sin_sub]
    calc
      _ = (‖z‖ * Real.sin z.arg) * (‖w‖ * Real.cos w.arg) -
          (‖z‖ * Real.cos z.arg) * (‖w‖ * Real.sin w.arg) := by ring
      _ = _ := by simp only [Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
  linarith only [hc,hv,he]

private theorem sin_diff_bound {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) π)
    (ht : t ∈ Set.Icc (0:ℝ) π) (hst : s ≤ t) :
    |Real.sin t - Real.sin s| ≤ Real.sin (t-s) := by
  have h₁ := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
  have h₂ := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have h₃ := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hst)
    ((sub_le_self _ hs.1).trans ht.2)
  apply abs_le.mpr
  constructor
  · have h := Real.sin_sub t (t-s)
    rw [sub_sub_cancel] at h
    linarith only [h, mul_le_of_le_one_right h₂ (Real.cos_le_one (t-s)),
      mul_le_mul_of_nonneg_right (Real.neg_one_le_cos t) h₃]
  · have h := Real.sin_add s (t-s)
    rw [add_sub_cancel] at h
    linarith only [h, mul_le_of_le_one_right h₁ (Real.cos_le_one (t-s)),
      mul_le_of_le_one_left h₃ (Real.cos_le_one s)]

/-- The upper-half ellipse is traversed in order. This avoids differentiating
a branch of the complex logarithm at the negative real endpoint. -/
theorem beta_mono (hH : 4 ≤ H) (hx : |x| ≤ 2) :
    MonotoneOn (beta H x) (Set.Icc 0 π) := by
  intro s hs t ht hst
  rcases hs.1.eq_or_lt with h | h
  · subst s
    rw [(phaseAngle hH hx).2.1]
    exact ((phaseAngle hH hx).2.2.2 t ht).1
  rcases hst.eq_or_lt with he | hlt
  · exact he ▸ le_rfl
  have hs' : s ∈ Set.Ioo (0:ℝ) π := ⟨h,hlt.trans_le ht.2⟩
  apply arg_compare (bracket_interior hH x hs') (bracket_hi hH x ht) (bracket_ne hH hx ht)
  have he : (bracket H x s).re * (bracket H x t).im -
      (bracket H x s).im * (bracket H x t).re =
      (1-rad H^2) * ((1+rad H^2)*Real.sin (t-s) -
        (rad H*x/2)*(Real.sin t - Real.sin s)) := by
    simp only [bracket_re, bracket_im, Real.sin_sub]
    ring
  rw [he]
  obtain ⟨hr,hr',hr''⟩ := rad_bounds hH
  apply mul_nonneg hr''.le
  apply sub_nonneg.mpr
  have hδ := sin_diff_bound hs ht hst
  have hδ' := (abs_nonneg _).trans hδ
  have hc : |rad H*x/2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith
  calc
    _ ≤ |rad H*x/2 * (Real.sin t - Real.sin s)| := le_abs_self _
    _ ≤ Real.sin (t-s) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hδ
    _ ≤ _ := le_mul_of_one_le_left hδ' (by nlinarith [sq_nonneg (rad H)])

end Lee.Phase

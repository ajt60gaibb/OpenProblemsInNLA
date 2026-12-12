import Lee.BiDef
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Continuation of a chosen root on an interval and the sign of a perturbed phase. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase

/-- Two continuous choices of the same root agree along the interval if they
agree initially and the reference choice never vanishes. -/
theorem phase_lift {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 s)) (hg : ContinuousOn g (Set.Icc 0 s))
    (hn : ∀ t ∈ Set.Icc (0:ℝ) s, g t ≠ 0) (h0 : f 0 = g 0)
    (he : ∀ t ∈ Set.Icc (0:ℝ) s, (f t)^N = (g t)^N) :
    ∀ t ∈ Set.Icc (0:ℝ) s, f t = g t := by
  have hc := isPreconnected_Icc.image (f / g) (hf.div hg hn)
  have hfin : ((f / g) '' Set.Icc 0 s).Finite := by
    refine (Polynomial.nthRootsFinset N (1:ℂ)).finite_toSet.subset ?_
    rintro _ ⟨t, ht, rfl⟩
    apply (Polynomial.mem_nthRootsFinset hN _).mpr
    rw [Pi.div_apply, div_pow, he t ht, div_self (pow_ne_zero _ (hn t ht))]
  have hsub := hc.isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  have hz : (0:ℝ) ∈ Set.Icc 0 s := Set.left_mem_Icc.mpr hs
  intro t ht
  have h : (f / g) t = (f / g) 0 :=
    hsub (Set.mem_image_of_mem _ ht) (Set.mem_image_of_mem _ hz)
  rw [Pi.div_apply, Pi.div_apply, h0, div_self (hn _ hz), div_eq_one_iff_eq (hn _ ht)] at h
  exact h

/-- An error smaller than the radius preserves the real-axis sign at every
integer multiple of π. -/
theorem phase_sign {j : ℕ} {u z : ℂ} {θ r : ℝ} (he : θ = (j:ℝ)*Real.pi)
    (h : u = (r:ℂ) * q θ) (_hr : 0 < r) (hz : ‖z-u‖ < r) :
    0 < (-1:ℝ)^j * z.re := by
  have hq : q θ = (((-1:ℝ)^j : ℝ) : ℂ) := by
    rw [q, he, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.ofReal_pow]
    simp
  have hu : u.re = r * (-1:ℝ)^j := by
    rw [h, hq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hδ := (Complex.abs_re_le_norm (z-u)).trans_lt hz
  rw [Complex.sub_re, hu, abs_lt] at hδ
  rcases neg_one_pow_eq_or ℝ j with h'|h' <;> rw [h'] at hδ ⊢ <;> linarith

end Lee.Phase

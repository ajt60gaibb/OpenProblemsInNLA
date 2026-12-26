import Lee.BiSignsBase
import Lee.BiSignsLift
import Lee.BiSignsPower
import Lee.BiCoeff

/-!
The normalized root first extends from the origin to the distinguished
boundary along a radius. Then its phase is determined along each semicircle
by the spectral factorization. The strict relative error of the approximant
preserves the sign at every integral multiple of π.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Phase
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Bi

variable {H N : ℕ} {A B : Mat N} {f : ℂ × ℂ → ℂ} {a b θ : ℝ}

theorem init (hN : 0 < N) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) (hu : a^2+b^2=1)
    (hf : Branch H N (tmat A B) f) :
    f (along a b 1) = ((‖f (along a b 1)‖:ℝ) : ℂ) := by
  let g (s : ℝ) := f (along a b s)
  have hm : MapsTo (fun s : ℝ => along a b s) (Icc 0 1) (ClosedBi H) := by
    intro s hs
    refine along_mem H hu ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact hs.2
  have hc : ContinuousOn g (Icc 0 1) := hf.cont.comp
    (show ContinuousOn (fun s : ℝ => along a b s) _ by unfold along; fun_prop) hm
  have hd : ContinuousOn (fun s => (‖g s‖:ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hc.norm
  have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : (‖g s‖:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf.ne _ (hm hs)))
  have hz : g 0 = (‖g 0‖:ℂ) := by simp [g,along,hf.origin]
  have he := phase_lift hN zero_le_one hc hd hn hz
    (radial_power ha hb hna hnb hu hf) 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [g, Complex.ofReal_one] using he

def path (a b θ : ℝ) : ℂ × ℂ := along a b (q θ)⁻¹

theorem path_mem (H : ℕ) (hu : a^2+b^2=1) (θ : ℝ) :
    path a b θ ∈ ClosedBi H := by
  have hn : ‖q θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  exact along_mem H hu (by rw [norm_inv, hn, inv_one])

theorem path_norm (hu : a^2+b^2=1) (θ : ℝ) :
    ‖(path a b θ).1‖ = 1 ∧ ‖(path a b θ).2‖ = 1 := by
  have hn : ‖q θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [path, along, norm_mul, norm_inv, hn, inv_one, mul_one]
  exact direction hu

theorem path_phase (hH : 4 ≤ H) (hN : 0 < N) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) (hu : a^2+b^2=1)
    (hf : Branch H N (tmat A B) f) (ht : θ ∈ Icc (0:ℝ) π) :
    q θ ^ deg H * f (path a b θ) =
      (‖f (path a b θ)‖:ℂ) * q (wave H (herm ha hb a b) θ) := by
  obtain ⟨hw,hw0,_⟩ := wave_properties hH hN (herm ha hb a b) (contraction_line hna hnb hu)
  let g (s : ℝ) := f (path a b s)
  have hq : Continuous q := by unfold q; fun_prop
  have hqn : ∀ s, q s ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hq0 : q 0 = 1 := by simp [q]
  have hp : Continuous (path a b) := by
    have hc : Continuous (fun t => (q t)⁻¹) := hq.inv₀ hqn
    exact (continuous_const.mul hc).prodMk (continuous_const.mul hc)
  have hc : ContinuousOn g (Icc 0 π) := hf.cont.comp hp.continuousOn (fun s _ => path_mem H hu s)
  have hc' : ContinuousOn (fun s => q s ^ deg H * g s) (Icc 0 π) :=
    (hq.pow _).continuousOn.mul hc
  have hd : ContinuousOn (fun s => (‖g s‖:ℂ) * q (wave H (herm ha hb a b) s)) (Icc 0 π) :=
    (Complex.continuous_ofReal.comp_continuousOn hc.norm).mul (hq.comp_continuousOn hw)
  have hn (s : ℝ) (_hs : s ∈ Icc (0:ℝ) π) :
      (‖g s‖:ℂ) * q (wave H (herm ha hb a b) s) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf.ne _ (path_mem H hu s))))
      (hqn _)
  have hz : q 0 ^ deg H * g 0 = (‖g 0‖:ℂ) * q (wave H (herm ha hb a b) 0) := by
    simp only [g, path, hw0, hq0, inv_one, one_pow, one_mul, mul_one]
    exact init hN ha hb hna hnb hu hf
  refine phase_lift hN Real.pi_pos.le hc' hd hn hz ?_ θ ht
  intro s hs
  apply phase_power hN hH (herm ha hb a b) (spectrum_bound ha hb hna hnb hu) hs
  unfold g
  rw [hf.power _ (path_mem H hu s)]
  simp only [path, along, ← div_eq_mul_inv, bidet_circle ha hb a b s hu]

theorem survives (hH : 4 ≤ H) (hN : 0 < N) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) (hu : a^2+b^2=1)
    (hf : Branch H N (tmat A B) f) {G : Coeff (deg H)}
    (he : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖torus G x y - f (x,y)‖ < ‖f (x,y)‖) :
    Alternates (deg H) (circle G a b) (wave H (herm ha hb a b)) := by
  intro s hs j _ hj
  let z := path a b s
  obtain ⟨hx,hy⟩ := path_norm hu s
  have h := he z.1 z.2 hx hy
  have hn : ‖q s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr := norm_pos_iff.mpr (hf.ne _ (path_mem H hu s))
  have hh : ‖q s ^ deg H * torus G z.1 z.2 - q s ^ deg H * f z‖ < ‖f z‖ := by
    rw [← mul_sub, norm_mul, norm_pow, hn, one_pow, one_mul]
    exact h
  have hsign := phase_sign hj (path_phase hH hN ha hb hna hnb hu hf hs) hr hh
  simpa only [circle, z, path, along, div_eq_mul_inv] using hsign

end Bi

/-- The uniform scalar bidisk approximation yields a single Hermitian
coefficient array for every direction of the Hermitian matrix pencil. -/
theorem torus_of_bidisk (h : BidiskEstimate) : TorusSigns := by
  intro H hH N hN A B ha hb hna hnb
  obtain ⟨J,hJ,hj⟩ := bidet_coeff H (tmat A B)
  have hz : torus J 0 0 = 1 := (hj _ _).trans (bidet_origin H _)
  have hn := bidet_nonzero hH ha hb hna hnb
  have hjn (x y : ℂ) (hx : ‖x‖ ≤ R H) (hy : ‖y‖ ≤ R H) : torus J x y ≠ 0 := by
    rw [hj]
    exact hn x y hx hy
  obtain ⟨f,G,hc,h0,hf,hG,he⟩ := h H hH N hN J hJ hz hjn
  have hbranch : Bi.Branch H N (tmat A B) f := by
    refine ⟨hc,h0,?_,?_⟩
    · intro z hz
      rw [hf z hz, hj]
    · intro z hz hzero
      have hh := hf z hz
      rw [hzero,zero_pow hN.ne'] at hh
      exact pow_ne_zero _ (hjn z.1 z.2 hz.1 hz.2) hh.symm
  exact ⟨G,hG,fun _ _ hu => Bi.survives hH hN ha hb hna hnb hu hbranch he⟩

end Lee.Phase

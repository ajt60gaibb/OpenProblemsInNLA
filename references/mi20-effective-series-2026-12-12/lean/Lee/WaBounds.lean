import Lee.WaEdge
import Lee.WaChart
import Lee.WaNumeric

/-!
Comparison between homogeneous coordinates and the affine root.
The large weight on the transition region controls the cutoff derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.Phase.Wt
open Filter Topology
open scoped Matrix ComplexOrder

variable {N H : ℕ} {z : X} {G : Coeff N} {η : ℝ} {f : ℂ × ℂ → ℂ}

private theorem lift_mass (hH : 4 ≤ H) (hN : 0 < N)
    (he : ∀ z ∈ ClosedBi H, f z ^ N = torus G z.1 z.2 ^ (deg H - k H))
    (hz : patch H z) :
    (‖homog G z‖^2)^(((deg H - k H : ℕ) : ℝ) / N) * ‖base z‖^(2*k H) =
      ‖liftFn (deg H) f z‖^2 := by
  have hn : deg H - k H + k H = deg H :=
    Nat.sub_add_cancel (by
      unfold deg
      exact Nat.le_mul_of_pos_left _ (by omega))
  have hnorm := congrArg norm (he (chart z) hz.2)
  rw [norm_pow, norm_pow] at hnorm
  rw [homog_eq G _ hz.1, norm_mul, norm_pow, liftFn, norm_mul, norm_pow]
  exact wa_factor (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hN hn hnorm

private theorem collar (hH : 4 ≤ H) (hz : patch H z) (hout : ¬ innerPatch H z) :
    ((1+pad H)^k H)^2 ≤ (1+‖(chart z).1‖^(2*k H)) * (1+‖(chart z).2‖^(2*k H)) := by
  have hs := pad_pos hH
  rw [← pow_mul, Nat.mul_comm]
  have hn : 0 ≤ 1 + pad H := by positivity
  have h : 1+pad H ≤ ‖(chart z).1‖ ∨ 1+pad H ≤ ‖(chart z).2‖ := by
    by_contra! h
    exact hout ⟨hz.1,h.1.le,h.2.le⟩
  rcases h with h|h
  · have hh := pow_le_pow_left₀ hn h (2*k H)
    nlinarith [show 0 ≤ ‖(chart z).1‖^(2*k H) * ‖(chart z).2‖^(2*k H) by positivity,
      show 0 ≤ ‖(chart z).2‖^(2*k H) by positivity]
  · have hh := pow_le_pow_left₀ hn h (2*k H)
    nlinarith [show 0 ≤ ‖(chart z).1‖^(2*k H) * ‖(chart z).2‖^(2*k H) by positivity,
      show 0 ≤ ‖(chart z).1‖^(2*k H) by positivity]

theorem weight_bounds (hH : 4 ≤ H) (hN : 0 < N) (G : Coeff N)
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus G x y ≠ 0)
    (he : ∀ z ∈ ClosedBi H, f z ^ N = torus G z.1 z.2 ^ (deg H - k H)) :
    ∃ η : ℝ, 0 < η ∧
      (∀ z ∈ U, patch H z → ¬ innerPatch H z →
        ‖liftFn (deg H) f z‖^2 * ((1+pad H)^k H)^2 ≤ Real.exp (weight H G η z)) ∧
      (∀ z ∈ U, base z ≠ 0 → ‖(chart z).1‖ ≤ 1+1/(k H : ℝ) →
        ‖(chart z).2‖ ≤ 1+1/(k H : ℝ) →
        Real.exp (weight H G η z) ≤ 1000 * ‖liftFn (deg H) f z‖^2) := by
  obtain ⟨ε,hε,he'⟩ := torus_margin hH G hne
  obtain ⟨η,hη,h⟩ := weight_regularize H hε he'
  have hk : 0 < k H := by
    have : 0 < H := by omega
    unfold k
    positivity
  refine ⟨η,hη,?_,?_⟩
  · intro z hz hp hout
    obtain ⟨hm,ha,_⟩ := h z hz hp
    rw [weight_exp_eq hp.1 hm, ← lift_mass hH hN he hp]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity))
      (collar hH hp hout) (by positivity) (mul_nonneg (Real.rpow_nonneg hm.le _) (by positivity))
  · intro z hz hb hx hy
    have hs : 1 + 1/(k H : ℝ) ≤ R H := by
      unfold R
      linarith [(radius_small hH).2.1, pad_pos hH]
    have hp : patch H z := ⟨hb,hx.trans hs,hy.trans hs⟩
    obtain ⟨hm,_,ha⟩ := h z hz hp
    have h₁ := edge_bound hk (norm_nonneg _) hx
    have h₂ := edge_bound hk (norm_nonneg _) hy
    have h₃ : (1+‖(chart z).1‖^(2*k H)) * (1+‖(chart z).2‖^(2*k H)) ≤ 500 :=
      (mul_le_mul (by linarith : 1+‖(chart z).1‖^(2*k H) ≤ 11)
        (by linarith : 1+‖(chart z).2‖^(2*k H) ≤ 11) (by positivity) (by norm_num)).trans
        (by norm_num)
    rw [weight_exp_eq hb hm, show (1000:ℝ) = 2*500 by norm_num, ← lift_mass hH hN he hp]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) h₃ (by positivity)
      (by positivity)).trans_eq ?_
    ring

end Lee.Phase.Wt

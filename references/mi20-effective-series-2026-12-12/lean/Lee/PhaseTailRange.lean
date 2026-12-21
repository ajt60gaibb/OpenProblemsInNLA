import Lee.PhaseTailSum

/-! Extend the estimate at cosine thresholds to all real thresholds. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Lee.Block Lee.Cert Matrix Real
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem cosine_tail {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {M : Mat N} {U : Mat n} (hm : M.IsHermitian) (hu : U.IsHermitian)
    (hm' : ‖M‖ ≤ 4) (hu' : ‖U‖ ≤ 4) {s : ℝ} (hs : 0 < s)
    (h : ∀ θ ∈ Set.Icc (0:ℝ) π,
      tail M (4*cos θ + s) / N ≤ tail U (4*cos θ) / n + 2*s ∧
      tail U (4*cos θ) / n ≤ tail M (4*cos θ - s) / N + 2*s) :
    ∀ t : ℝ, tail M (t+s) / N ≤ tail U t / n + 2*s ∧
      tail U (t+s) / n ≤ tail M t / N + 2*s := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h' (t : ℝ) :
      tail M (t+s) / N ≤ tail U t / n + 2*s ∧
      tail U t / n ≤ tail M (t-s) / N + 2*s := by
    rcases lt_or_ge t (-4) with ht|ht
    · rw [phase_support_left hu (by linarith : t < -‖U‖),
        phase_support_left hm (by linarith : t-s < -‖M‖),
        div_self hn'.ne', div_self hN'.ne']
      exact ⟨((div_le_one hN').mpr (phase_count_range hm _).2).trans
        (le_add_of_nonneg_right (by positivity)), le_add_of_nonneg_right (by positivity)⟩
    rcases le_or_gt t 4 with h₄|h₄
    · obtain ⟨θ,hθ,rfl⟩ := phase_threshold ⟨ht,h₄⟩
      exact h θ hθ
    · rw [tail_zero_of_bound hu (by linarith : ‖U‖ ≤ t),
        tail_zero_of_bound hm (by linarith : ‖M‖ ≤ t+s), zero_div, zero_div]
      exact ⟨by positivity, add_nonneg
        (div_nonneg (phase_count_range hm _).1 hN'.le) (by positivity)⟩
  intro t
  exact ⟨(h' t).1, by simpa only [add_sub_cancel_right] using (h' (t+s)).2⟩

end Lee.Phase

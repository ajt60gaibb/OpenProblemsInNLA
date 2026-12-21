import Lee.WaDefs
import Lee.WtCompact

/-! Continuity and nonvanishing of the homogenized polynomial on the
part of the two spheres belonging to the closed bidisk. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt

theorem homog_cts {n : ℕ} (C : Coeff n) : Continuous (homog C) := by
  unfold homog
  fun_prop

theorem torus_diff {n : ℕ} (C : Coeff n) :
    Differentiable ℂ (fun z : ℂ × ℂ => torus C z.1 z.2) := by
  unfold torus
  fun_prop

theorem homog_eq {n : ℕ} (C : Coeff n) (z : X) (hz : base z ≠ 0) :
    homog C z = base z ^ n * torus C (chart z).1 (chart z).2 := by
  have he (a b : ℂ) (ha : a ≠ 0) (i : Fin (n+1)) :
      a ^ (n - i.val) * b ^ i.val = a ^ n * (b/a) ^ i.val := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    rw [div_pow, pow_sub₀ _ ha hi]
    ring
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hz
  simp only [homog, torus, base, chart, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [he _ _ hl, he _ _ hr]
  ring

theorem patch_bounds {z : X} (hz : z ∈ U) (H : ℕ) :
    patch H z ↔ ‖z.1.2‖ ≤ R H * ‖z.1.1‖ ∧ ‖z.2.2‖ ≤ R H * ‖z.2.1‖ := by
  have hb (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
      (h : ‖b‖ ≤ R H * ‖a‖) : a ≠ 0 := by
    intro he
    rw [he, norm_zero, mul_zero] at h
    rw [he, norm_zero, le_antisymm h (norm_nonneg _)] at hab
    norm_num at hab
  simp only [patch, base, chart, ClosedBi, Set.mem_ofPred_eq, norm_div, mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨ha,hb'⟩,hc,hd⟩
    exact ⟨(div_le_iff₀ (norm_pos_iff.mpr ha)).mp hc,
      (div_le_iff₀ (norm_pos_iff.mpr hb')).mp hd⟩
  · rintro ⟨h₁,h₂⟩
    have ha := hb _ _ hz.1 h₁
    have hb' := hb _ _ hz.2 h₂
    exact ⟨⟨ha,hb'⟩,(div_le_iff₀ (norm_pos_iff.mpr ha)).mpr h₁,
      (div_le_iff₀ (norm_pos_iff.mpr hb')).mpr h₂⟩

theorem compact_patch (H : ℕ) : IsCompact {z ∈ U | patch H z} := by
  have he : {z ∈ U | patch H z} =
      U ∩ ({z : X | ‖z.1.2‖ ≤ R H * ‖z.1.1‖} ∩
        {z : X | ‖z.2.2‖ ≤ R H * ‖z.2.1‖}) := by
    ext z
    exact and_congr_right (fun hz => patch_bounds hz H)
  rw [he]
  exact compact_U.inter_right ((isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop)))

theorem torus_margin {H N : ℕ} (_hH : 4 ≤ H) (C : Coeff N)
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus C x y ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ U, patch H z → ε ≤ ‖homog C z‖^2 := by
  by_cases he : {z ∈ U | patch H z}.Nonempty
  · obtain ⟨z,hz,hmin⟩ := (compact_patch H).exists_isMinOn he
      (((homog_cts C).norm.pow 2).continuousOn)
    have hpos : homog C z ≠ 0 := by
      rw [homog_eq C z hz.2.1]
      exact mul_ne_zero (pow_ne_zero _ hz.2.1) (hne _ _ hz.2.2.1 hz.2.2.2)
    exact ⟨_,pow_pos (norm_pos_iff.mpr hpos) 2,fun _ hu hp => hmin ⟨hu,hp⟩⟩
  exact ⟨1,one_pos,fun z hz hp => (he ⟨z,hz,hp⟩).elim⟩

end Lee.Phase.Wt

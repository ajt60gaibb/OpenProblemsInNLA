import Lee.WaDefs

/-! Equivariance of an affine lift with a cutoff, and local vanishing
at every point of the two spheres outside the affine patch. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Filter Topology

def cut (n : ℕ) (f : ℂ × ℂ → ℂ) (c : ℂ → ℂ) : F := fun z =>
  if base z = 0 then 0 else liftFn n f z * (c (chart z).1 * c (chart z).2)

theorem cut_equiv (n : ℕ) (f : ℂ × ℂ → ℂ) (c : ℂ → ℂ) :
    Equiv n (cut n f c) := by
  intro a b ha hb z _
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  have hbz : base (a • z.1, b • z.2) = a * b * base z := by
    simp only [base, Prod.smul_fst, smul_eq_mul]
    ring
  have hcz : chart (a • z.1, b • z.2) = chart z := by
    simp only [chart, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_div_mul_left _ _ ha', mul_div_mul_left _ _ hb']
  simp only [cut, liftFn, hbz, hcz]
  by_cases h : base z = 0
  · simp [h]
  · rw [ite_eq_right (mul_ne_zero (mul_ne_zero ha' hb') h), ite_eq_right h, mul_pow, mul_pow]
    ring

private theorem affine_of_bound (v : V) {r : ℝ} (hv : ‖v.1‖^2 + ‖v.2‖^2 = 1)
    (h : ‖v.2‖ ≤ r * ‖v.1‖) : v.1 ≠ 0 ∧ ‖v.2 / v.1‖ ≤ r := by
  have hv1 : v.1 ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at h
    have hz' := le_antisymm h (norm_nonneg _)
    simp [hz, hz'] at hv
  exact ⟨hv1, by rw [norm_div]; exact (div_le_iff₀ (norm_pos_iff.mpr hv1)).mpr h⟩

theorem cut_zero {H : ℕ} (n : ℕ) (f : ℂ × ℂ → ℂ) {c : ℂ → ℂ}
    (hc : ∀ t, 1 + 2 * pad H ≤ ‖t‖ → c t = 0) {z : X} (hz : z ∈ U)
    (hp : ¬patch H z) :
    cut n f c =ᶠ[𝓝 z] (fun _ => 0) := by
  let S := {v : X | ‖v.1.2‖ ≤ R H * ‖v.1.1‖} ∩ {v : X | ‖v.2.2‖ ≤ R H * ‖v.2.1‖}
  have hS : IsClosed S :=
    (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hz' : z ∈ Sᶜ := by
    intro hs
    obtain ⟨hx, hx'⟩ := affine_of_bound z.1 hz.1 hs.1
    obtain ⟨hy, hy'⟩ := affine_of_bound z.2 hz.2 hs.2
    exact hp ⟨mul_ne_zero hx hy, hx', hy'⟩
  filter_upwards [hS.isOpen_compl.mem_nhds hz'] with v hv
  unfold cut
  split
  · rfl
  · rename_i h
    have hx : v.1.1 ≠ 0 := left_ne_zero_of_mul h
    have hy : v.2.1 ≠ 0 := right_ne_zero_of_mul h
    have hn : ¬(‖v.1.2‖ ≤ R H * ‖v.1.1‖ ∧ ‖v.2.2‖ ≤ R H * ‖v.2.1‖) := hv
    rcases not_and_or.mp hn with hl | hr
    · have h₁ : R H ≤ ‖(chart v).1‖ := by
        change R H ≤ ‖v.1.2 / v.1.1‖
        rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hx)]
        exact le_of_not_ge hl
      rw [hc _ h₁, zero_mul, mul_zero]
    · have h₂ : R H ≤ ‖(chart v).2‖ := by
        change R H ≤ ‖v.2.2 / v.2.1‖
        rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hy)]
        exact le_of_not_ge hr
      rw [hc _ h₂, mul_zero, mul_zero]

end Lee.Phase.Wt

import Lee.WaDefs
import Lee.WpDef

/-! Estimates for a smooth logarithmic weight on a fixed affine chart. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Filter Topology
open scoped Matrix ComplexOrder

variable {N H : ℕ} {z : X} {G : Coeff N} {η : ℝ}

private theorem edge_le_two (n : ℕ) {v : V} (hv : ‖v.1‖^2+‖v.2‖^2=1) :
    edge n v ≤ 2 := by
  have ha : ‖v.1‖ ≤ 1 := by nlinarith [sq_nonneg ‖v.2‖]
  have hb : ‖v.2‖ ≤ 1 := by nlinarith [sq_nonneg ‖v.1‖]
  unfold edge
  linarith [pow_le_one₀ (n := 2*n) (norm_nonneg _) ha,
    pow_le_one₀ (n := 2*n) (norm_nonneg _) hb]

private theorem edges_nn (n : ℕ) (z : X) : 0 ≤ edges n z := by
  unfold edges edge
  positivity

theorem edges_le_four (n : ℕ) (hz : z ∈ U) : edges n z ≤ 4 := by
  have h := mul_le_mul (edge_le_two n hz.1) (edge_le_two n hz.2)
    (by unfold edge; positivity) (by norm_num)
  exact h.trans_eq (by norm_num)

private theorem edge_split (n : ℕ) {v : V} (h : v.1 ≠ 0) :
    edge n v = ‖v.1‖^(2*n) * (1 + ‖v.2/v.1‖^(2*n)) := by
  rw [edge, mul_add, mul_one, norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]

theorem edges_split (n : ℕ) (h : base z ≠ 0) :
    edges n z = ‖base z‖^(2*n) *
      ((1+‖(chart z).1‖^(2*n)) * (1+‖(chart z).2‖^(2*n))) := by
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h
  rw [edges, edge_split n hl, edge_split n hr]
  simp only [base, chart, norm_mul, mul_pow]
  ring

theorem wa_factor {l n k : ℕ} {a b c : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c)
    (hN : 0 < N) (hn : l+k=n) (he : c ^ N = b ^ l) :
    ((a^N*b)^2)^((l:ℝ)/N) * a^(2*k) = (a^n*c)^2 := by
  have h0 : (N:ℝ) ≠ 0 := by positivity
  have he' : ((a^N*b)^2)^((l:ℝ)/N) = (a^l*c)^2 := by
    refine (pow_left_inj₀ (by positivity) (by positivity) hN.ne').mp ?_
    rw [← Real.rpow_mul_natCast (sq_nonneg _) _ N, div_mul_cancel₀ _ h0, Real.rpow_natCast,
      ← pow_mul, mul_comm 2 l, pow_mul, mul_pow, ← pow_mul, mul_comm N l, pow_mul,
      ← pow_mul (a^l*c), mul_comm 2 N, pow_mul, mul_pow (a^l) c, he]
  rw [he', ← hn, pow_add, mul_comm 2 k, pow_mul, ← mul_pow]
  ring

theorem regularizer {ε α : ℝ} (he : 0 < ε) (ha : 0 ≤ α) : ∃ η : ℝ, 0 < η ∧
    ∀ a b : ℝ, ε ≤ a → 0 ≤ b → b ≤ 4 → (a+η*b)^α ≤ 2*a^α := by
  have hs : ∀ᶠ u in 𝓝[>] (1:ℝ), u^α < 2 := by
    exact (Real.continuousAt_rpow_const 1 α (.inr ha)).continuousWithinAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨u,hu,hu'⟩ := (hs.and (eventually_mem_nhdsWithin)).exists
  have h1 : 1 < u := hu'
  refine ⟨(u-1)*ε/4, by positivity, ?_⟩
  intro a b h hb hb'
  have ha' := he.trans_le h
  have h0 : 0 ≤ (u-1)*ε/4 := by positivity
  have hle : a+(u-1)*ε/4*b ≤ u*a := by
    linarith [mul_le_mul_of_nonneg_left hb' h0, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1.le)]
  refine (Real.rpow_le_rpow (by positivity) hle ha).trans ?_
  rw [Real.mul_rpow (by linarith) ha'.le]
  exact mul_le_mul_of_nonneg_right hu.le (Real.rpow_nonneg ha'.le _)

theorem weight_exp_eq (h : base z ≠ 0) (hm : 0 < mass G η z) :
    Real.exp (weight H G η z) = (mass G η z)^(((deg H - k H : ℕ) : ℝ) / N) *
      ‖base z‖^(2*k H) * ((1+‖(chart z).1‖^(2*k H)) * (1+‖(chart z).2‖^(2*k H))) := by
  have hb : 0 < ‖base z‖ := norm_pos_iff.mpr h
  have he : 0 < edges (k H) z := by rw [edges_split _ h]; positivity
  rw [weight, Real.exp_add, Real.exp_log he, mul_comm _ (Real.log _),
    ← Real.rpow_def_of_pos hm, edges_split _ h, mul_assoc]

theorem weight_regularize (H : ℕ) {ε : ℝ} (he : 0 < ε)
    (hε : ∀ z ∈ U, patch H z → ε ≤ ‖homog G z‖^2) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ U, patch H z →
      0 < mass G η z ∧
      (‖homog G z‖^2)^(((deg H - k H : ℕ) : ℝ) / N) ≤
        (mass G η z)^(((deg H - k H : ℕ) : ℝ) / N) ∧
      (mass G η z)^(((deg H - k H : ℕ) : ℝ) / N) ≤
        2*(‖homog G z‖^2)^(((deg H - k H : ℕ) : ℝ) / N) := by
  have ha : 0 ≤ (((deg H - k H : ℕ) : ℝ) / N) := by positivity
  obtain ⟨u,hu,h⟩ := regularizer he ha
  refine ⟨u,hu,fun z hz hp => ?_⟩
  have hu' := edges_nn N z
  have hb : ‖homog G z‖^2 ≤ mass G u z := le_add_of_nonneg_right (by positivity)
  exact ⟨(he.trans_le (hε z hz hp)).trans_le hb, Real.rpow_le_rpow (by positivity) hb ha,
    h _ _ (hε z hz hp) hu' (edges_le_four _ hz)⟩

end Lee.Phase.Wt

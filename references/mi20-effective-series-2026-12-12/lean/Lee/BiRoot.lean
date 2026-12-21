import Lee.BiDef
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
A zero-free polynomial on a closed bidisk has a holomorphic logarithm nearby.
We partition each radial segment by the same finite mesh. The ratio of values
at consecutive points lies in the slit plane by compactness, so the sum of
principal logarithms is a single-valued branch on a neighbourhood.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Filter Topology

variable {H N : ℕ}

private theorem compact_closedBi (H : ℕ) : IsCompact (ClosedBi H) := by
  have he : ClosedBi H = (Metric.closedBall (0 : ℂ) (R H)) ×ˢ
      (Metric.closedBall (0 : ℂ) (R H)) := by
    ext z
    simp [ClosedBi, Metric.mem_closedBall]
  rw [he]
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

private def ray (J : Coeff N) (t : ℝ) (z : ℂ × ℂ) : ℂ :=
  torus J ((t : ℂ) * z.1) ((t : ℂ) * z.2)

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private theorem analytic_ray (J : Coeff N) (t : ℝ) (z : ℂ × ℂ) :
    AnalyticAt ℂ (ray J t) z := by
  unfold ray torus
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  fun_prop

private theorem ray_ne (J : Coeff N)
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus J x y ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {z : ℂ × ℂ} (hz : z ∈ ClosedBi H) :
    ray J t z ≠ 0 := by
  have norm_bound (u : ℂ) (hu : ‖u‖ ≤ R H) : ‖(t : ℂ)*u‖ ≤ R H := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu
  exact hne _ _ (norm_bound _ hz.1) (norm_bound _ hz.2)

private theorem mesh_exists (J : Coeff N)
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus J x y ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ ClosedBi H,
      ray J (t+1/M) z / ray J t z ∈ Complex.slitPlane := by
  let V := Set.Icc (0 : ℝ) 1 ×ˢ ClosedBi H
  have hc : IsCompact V := isCompact_Icc.prod (compact_closedBi H)
  have he : ∀ᶠ h : ℝ in 𝓝 0, ∀ w ∈ V,
      ray J (w.1+h) w.2 / ray J w.1 w.2 ∈ Complex.slitPlane := by
    apply hc.eventually_forall_of_forall_eventually
    intro w hw
    have hu := ray_ne J hne hw.1 hw.2
    have hcont : ContinuousAt (fun b : ℝ × (ℝ × ℂ × ℂ) =>
        ray J (b.2.1 + b.1) b.2.2 / ray J b.2.1 b.2.2) (0,w) := by
      refine ContinuousAt.div₀ ?_ ?_ hu <;> unfold ray torus <;> fun_prop
    apply hcont.eventually
    apply Complex.isOpen_slitPlane.eventually_mem
    simp [hu]
  obtain ⟨M, hM⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually he).exists
  refine ⟨M+1, Nat.succ_pos _, ?_⟩
  intro t ht z hz
  simpa only [Nat.cast_add, Nat.cast_one] using hM (t,z) ⟨ht,hz⟩

/-- A normalized branch of log on a neighbourhood of the closed bidisk. -/
theorem bi_log (J : Coeff N) (hj : torus J 0 0 = 1)
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus J x y ≠ 0) :
    ∃ L : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ L (ClosedBi H) ∧ L (0,0) = 0 ∧
      ∀ z ∈ ClosedBi H, ∀ᶠ w in 𝓝 z, Complex.exp (L w) = torus J w.1 w.2 := by
  obtain ⟨M, hM, hm⟩ := mesh_exists J hne
  have hm0 : (0 : ℝ) < M := by exact_mod_cast hM
  have step (i : ℕ) (hi : i ≤ M) :
      ∃ L : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ L (ClosedBi H) ∧ L (0,0) = 0 ∧
        ∀ z ∈ ClosedBi H, ∀ᶠ w in 𝓝 z, Complex.exp (L w) = ray J (i/M) w := by
    induction i with
    | zero =>
      refine ⟨fun _ => 0, fun _ _ => analyticAt_const, rfl, ?_⟩
      intro z _
      exact Eventually.of_forall (fun w => by simp [ray,hj])
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      obtain ⟨L,hL,h0,he⟩ := ih hi'
      let t := (i:ℝ)/M
      have ht : t ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by unfold t; positivity, (div_le_one hm0).mpr (by exact_mod_cast hi')⟩
      let g := ray J (t+1/M) / ray J t
      have hg (z : ℂ × ℂ) (hz : z ∈ ClosedBi H) :
          AnalyticAt ℂ g z :=
        (analytic_ray J _ _).div (analytic_ray J _ _) (ray_ne J hne ht hz)
      refine ⟨fun z => L z + Complex.log (g z), ?_, ?_, ?_⟩
      · intro z hz
        exact (hL z hz).add ((hg z hz).clog (hm t ht z hz))
      · simp [h0,g,ray,hj]
      · intro z hz
        have hslit : g z ∈ Complex.slitPlane := hm t ht z hz
        filter_upwards [he z hz, (hg z hz).continuousAt.eventually_ne
            (Complex.slitPlane_ne_zero hslit),
            (analytic_ray J t z).continuousAt.eventually_ne (ray_ne J hne ht hz)]
          with w hw hg0 hr0
        rw [Complex.exp_add, hw, Complex.exp_log hg0, Nat.cast_succ, add_div]
        exact mul_div_cancel₀ _ hr0
  obtain ⟨L,hL,h0,he⟩ := step M le_rfl
  refine ⟨L,hL,h0,?_⟩
  intro z hz
  simpa [ray,hm0.ne'] using he z hz

/-- A normalized analytic root. The identity holds on a neighbourhood of each
point of the closed bidisk. -/
theorem bi_root_nhd (hN : 0 < N) (J : Coeff N) (hj : torus J 0 0 = 1)
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus J x y ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f (ClosedBi H) ∧ f (0,0) = 1 ∧
      ∀ z ∈ ClosedBi H, ∀ᶠ w in 𝓝 z, f w ^ N = torus J w.1 w.2 ^ (deg H - k H) := by
  obtain ⟨L,hL,h0,he⟩ := bi_log J hj hne
  let c : ℂ := ((deg H - k H : ℕ) : ℂ) / N
  refine ⟨fun z => Complex.exp (c * L z),
    fun z hz => ((analyticAt_const (v := c)).mul (hL z hz)).cexp', ?_, ?_⟩
  · simp [h0]
  · intro z hz
    filter_upwards [he z hz] with w hw
    have hc : (N:ℂ) * c = ((deg H - k H : ℕ) : ℂ) := by
      exact mul_div_cancel₀ _ (by exact_mod_cast hN.ne')
    rw [← Complex.exp_nat_mul, ← mul_assoc, hc, Complex.exp_nat_mul, hw]

theorem bi_root (hN : 0 < N) (J : Coeff N) (hj : torus J 0 0 = 1)
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus J x y ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f (ClosedBi H) ∧ f (0,0) = 1 ∧
      ∀ z ∈ ClosedBi H, f z ^ N = torus J z.1 z.2 ^ (deg H - k H) := by
  obtain ⟨f,hf,h0,he⟩ := bi_root_nhd hN J hj hne
  exact ⟨f,hf,h0,fun z hz => (he z hz).self_of_nhds⟩

end Lee.Phase

import Lee.PhaseDef
import Lee.TailBasic
import Lee.TailClip

/-!
Comparison in arbitrary directions from the normalized affine pencil.
Strict spectral counts at a boundary threshold are recovered using the
gap above the threshold in the finite spectrum.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Matrix Lee.Block Lee.Cert Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
  {C D : Matrix (Fin k) (Fin k) ℂ} {e : ℝ}

theorem phase_axial_bounds
    (h : ∀ t : ℝ, ‖t • A + B‖ ≤ 4 * Real.sqrt (1 + t^2)) :
    ‖A‖ ≤ 4 ∧ ‖B‖ ≤ 4 := by
  constructor
  · by_contra! hA
    let t := (5 + ‖B‖) / (‖A‖ - 4)
    have h₀ : 0 < ‖A‖ - 4 := sub_pos.mpr hA
    have ht : 0 < t := by unfold t; positivity
    have hu : t * (‖A‖ - 4) = 5 + ‖B‖ := div_mul_cancel₀ _ h₀.ne'
    have hs : Real.sqrt (1 + t^2) ≤ 1 + t :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    have hn := norm_sub_le (t • A + B) B
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hn
    linarith [h t]
  · simpa using h 0

theorem phase_tail_smul (ha : A.IsHermitian) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    tail (s • A) (s*t) = tail A t := by
  have he : s • A = cfc (fun x : ℝ => s * id x) A := by
    rw [cfc_const_mul s id A, cfc_id ℝ A ha.isSelfAdjoint]
  rw [he, tail, tail, spectralSum_eq _ ha, spectralSum, ha.charpoly_cfc_eq, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, id_eq]
    change (∑ i, if s*t < s * ha.eigenvalues i then (1:ℝ) else 0) = _
    simp only [mul_lt_mul_iff_right₀ hs]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

private theorem phase_tail_perturb (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    tail (A+B) (t+‖B‖) ≤ tail A t := by
  simpa only [tail_zero_of_bound hb le_rfl, add_zero] using tail_add_le ha hb t ‖B‖

private theorem phase_tail_gap (ha : A.IsHermitian) (t : ℝ) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 t)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), tail A t ≤ tail A (f u) := by
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, t < ha.eigenvalues i → f u < ha.eigenvalues i := by
    apply eventually_all.mpr
    intro i
    by_cases h : t < ha.eigenvalues i
    · exact (hf.eventually_lt_const h).mono fun _ hu _ => hu
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [he] with u hu
  rw [tail, tail, spectralSum_eq _ ha, spectralSum_eq _ ha]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : t < ha.eigenvalues i
  · rw [ite_eq_left h, ite_eq_left (hu i h)]
  · rw [ite_eq_right h]
    split <;> norm_num

/-- Fill in the missing horizontal direction without requiring
continuity of a strict spectral count at an eigenvalue. -/
theorem phase_directional_closed
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian)
    (h : ∀ a b t : ℝ, b ≠ 0 →
      tail (a • A + b • B) (t + (|a| + |b|)*e) / n ≤
      tail (a • C + b • D) t / k + 2*e) : Directional A B C D 1 1 e := by
  intro a b t
  rw [mul_one, mul_one]
  by_cases h0 : b = 0
  swap
  · exact h a b t h0
  subst b
  rw [zero_smul, add_zero, zero_smul, add_zero, abs_zero, add_zero]
  let F := fun u : ℝ => t + ‖u • D‖ + (|a| + |u|)*e + ‖-(u • B)‖
  have hf : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (t+|a| * e)) := by
    simpa [F] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have ha' := ha.smul (show IsSelfAdjoint a from star_trivial _)
  have hc' := hc.smul (show IsSelfAdjoint a from star_trivial _)
  obtain ⟨u,hu,hp⟩ := ((phase_tail_gap ha' _ ht).and
    (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))).exists
  have hp' : 0 < u := hp
  have hb' := hb.smul (show IsSelfAdjoint u from star_trivial _)
  have hd' := hd.smul (show IsSelfAdjoint u from star_trivial _)
  have hu₁ := phase_tail_perturb (ha'.add hb') hb'.neg (t + ‖u • D‖ + (|a| + |u|)*e)
  rw [add_neg_cancel_right] at hu₁
  refine (div_le_div_of_nonneg_right (hu.trans hu₁) (Nat.cast_nonneg _)).trans ?_
  exact (h a u (t + ‖u • D‖) hp'.ne').trans
    (add_le_add_left (div_le_div_of_nonneg_right (phase_tail_perturb hc' hd' t)
      (Nat.cast_nonneg _)) _)

private theorem unit_direction (a b : ℝ) (hb : b ≠ 0) :
    let r := Real.sqrt (a^2+b^2)
    0 < r ∧ (a/r)^2 + (b/r)^2 = 1 ∧ b/r ≠ 0 ∧ r ≤ |a| + |b| := by
  let r := Real.sqrt (a^2+b^2)
  have hp : 0 < a^2 + b^2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  refine ⟨hr, ?_, div_ne_zero hb hr.ne', ?_⟩
  · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hp.le, div_self hp.ne']
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]⟩

private theorem scale_back (A B : Mat n) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    r • ((a/r) • A + (b/r) • B) = a • A + b • B := by
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']

private theorem directions (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (he : 0 < e)
    (h : ∀ a b : ℝ, a^2+b^2=1 → b ≠ 0 → ∀ t : ℝ,
      tail (a • A + b • B) (t+e) / n ≤ tail (a • C + b • D) t / k + 2*e) :
    Directional A B C D 1 1 e := by
  apply phase_directional_closed ha hb hc hd
  intro a b t hb'
  let r := Real.sqrt (a^2+b^2)
  obtain ⟨hr,hu,hne,hbnd⟩ := unit_direction a b hb'
  change 0 < r at hr
  have hv := h (a/r) (b/r) hu hne (t/r)
  rw [← phase_tail_smul (herm ha hb _ _) hr, ← phase_tail_smul (herm hc hd _ _) hr,
    scale_back _ _ _ _ hr, scale_back _ _ _ _ hr, mul_add, mul_div_cancel₀ _ hr.ne'] at hv
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hv
  exact tail_anti (herm ha hb a b) (add_le_add_right
    (mul_le_mul_of_nonneg_right hbnd he.le) _)

/-- Homogeneity recovers each direction with nonzero second coefficient.
A one-sided perturbation supplies the horizontal axis, including its
eigenvalue thresholds. -/
theorem allDirections {N n : ℕ} (_hN : 0 < N) (_hn : 0 < n) {A B : Mat N} {C D : Mat n}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian) (hd : D.IsHermitian)
    {e : ℝ} (he : 0 < e)
    (h : ∀ a b : ℝ, a^2+b^2=1 → b ≠ 0 → ‖a • C + b • D‖ ≤ 4 ∧
      ∀ t : ℝ, tail (a • A + b • B) (t+e) / N ≤ tail (a • C + b • D) t / n + 2*e ∧
        tail (a • C + b • D) (t+e) / n ≤ tail (a • A + b • B) t / N + 2*e) :
    ‖C‖ ≤ 4 ∧ ‖D‖ ≤ 4 ∧ Directional A B C D 1 1 e ∧ Directional C D A B 1 1 e := by
  have hn : ∀ t : ℝ, ‖t • C + D‖ ≤ 4 * Real.sqrt (1 + t^2) := by
    intro t
    let r := Real.sqrt (t^2+(1:ℝ)^2)
    obtain ⟨hr,hu,hne,_⟩ := unit_direction t 1 one_ne_zero
    change 0 < r at hr
    have hu' := mul_le_mul_of_nonneg_left (h (t/r) (1/r) hu hne).1 hr.le
    rw [← Real.norm_of_nonneg hr.le, ← norm_smul, Real.norm_of_nonneg hr.le,
      scale_back _ _ _ _ hr, one_smul, mul_comm r 4] at hu'
    simpa only [r, one_pow, add_comm (t^2) 1] using hu'
  obtain ⟨hC,hD⟩ := phase_axial_bounds hn
  exact ⟨hC,hD,
    directions ha hb hc hd he (fun a b u v t => ((h a b u v).2 t).1),
    directions hc hd ha hb he (fun a b u v t => ((h a b u v).2 t).2)⟩

end Lee.Phase

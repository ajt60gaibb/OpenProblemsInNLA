import NLA.TR23.RankBasics

namespace NLA.TR23

open Filter
open scoped BigOperators Topology

noncomputable section

private def leftWords {A : Type*} {N M : ℕ} (x : Fin (N + M) → A) : Fin N → A :=
  fun i ↦ x (i.castAdd M)

private def rightWords {A : Type*} {N M : ℕ} (x : Fin (N + M) → A) : Fin M → A :=
  fun i ↦ x (i.natAdd N)

private theorem power_add (T : Tensor) {N M : ℕ}
    (x : (Fin (N + M) → Fin 3) × (Fin (N + M) → Fin 3) ×
      (Fin (N + M) → Fin 3) × (Fin (N + M) → Fin 2)) :
    power T (N + M) x =
      power T N (leftWords x.1, leftWords x.2.1, leftWords x.2.2.1, leftWords x.2.2.2) *
      power T M (rightWords x.1, rightWords x.2.1, rightWords x.2.2.1, rightWords x.2.2.2) := by
  unfold power
  rw [Fin.prod_univ_add]
  rfl

private theorem hasRankLE_power_add {T : Tensor} {N M r s : ℕ}
    (hN : HasRankLE (power T N) r) (hM : HasRankLE (power T M) s) :
    HasRankLE (power T (N + M)) (r * s) := by
  obtain ⟨a, b, c, d, hN⟩ := hN
  obtain ⟨a', b', c', d', hM⟩ := hM
  let e : Fin (r * s) ≃ Fin r × Fin s := finProdFinEquiv.symm
  refine ⟨fun j w ↦ a (e j).1 (leftWords w) * a' (e j).2 (rightWords w),
    fun j w ↦ b (e j).1 (leftWords w) * b' (e j).2 (rightWords w),
    fun j w ↦ c (e j).1 (leftWords w) * c' (e j).2 (rightWords w),
    fun j w ↦ d (e j).1 (leftWords w) * d' (e j).2 (rightWords w), fun x ↦ ?_⟩
  let f (i : Fin r) := a i (leftWords x.1) * b i (leftWords x.2.1) *
    c i (leftWords x.2.2.1) * d i (leftWords x.2.2.2)
  let g (j : Fin s) := a' j (rightWords x.1) * b' j (rightWords x.2.1) *
    c' j (rightWords x.2.2.1) * d' j (rightWords x.2.2.2)
  let term (p : Fin r × Fin s) := f p.1 * g p.2
  have hsum : (∑ p, term p) = (∑ i, f i) * ∑ j, g j := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [power_add, hN, hM]
  change ((∑ i, f i) * ∑ j, g j) = _
  rw [← hsum, ← e.sum_comp term]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [term, f, g]; ring

/-- Ordinary rank is submultiplicative under the original grouping of modes. -/
theorem tensorRank_power_add_le (T : Tensor) (N M : ℕ) :
    tensorRank (power T (N + M)) ≤ tensorRank (power T N) * tensorRank (power T M) :=
  rank_le_of_hasRankLE (hasRankLE_power_add (tensorRank_isLeast (power T N)).1
    (tensorRank_isLeast (power T M)).1)

private theorem rank_pos {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {T : Coefficients A B C D} (hT : T ≠ 0) : 0 < tensorRank T := by
  by_contra! hn
  have hr : tensorRank T = 0 := Nat.eq_zero_of_le_zero hn
  have hfac := (tensorRank_isLeast T).1
  change HasRankLE T (tensorRank T) at hfac
  rw [hr] at hfac
  obtain ⟨_, _, _, _, h⟩ := hfac
  apply hT
  funext x
  simpa using h x

private theorem power_ne_zero {T : Tensor} (hT : T ≠ 0) (N : ℕ) : power T N ≠ 0 := by
  have hx : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  obtain ⟨x, hx⟩ := hx
  intro h
  let w : (Fin N → Fin 3) × (Fin N → Fin 3) × (Fin N → Fin 3) × (Fin N → Fin 2) :=
    (fun _ ↦ x.1, fun _ ↦ x.2.1, fun _ ↦ x.2.2.1, fun _ ↦ x.2.2.2)
  have hw : power T N w = T x ^ N := by
    rcases x with ⟨a, b, c, d⟩
    simp [power, w]
  exact (pow_ne_zero N hx) (hw ▸ congrFun h w)

private theorem rank_power_zero (N : ℕ) (hN : 0 < N) : tensorRank (power 0 N) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply rank_le_of_hasRankLE
  refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun x ↦ ?_⟩
  let i : Fin N := ⟨0, hN⟩
  rw [power, Fin.sum_univ_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) rfl

/-- The root limit exists and is bounded above by each finite positive-power root. -/
theorem exists_root_limit_le_power (T : Tensor) :
    ∃ R : ℝ, Tendsto (rootSequence T) atTop (nhds R) ∧
      ∀ N : ℕ, 0 < N → R ≤ (tensorRank (power T N) : ℝ) ^ ((1 : ℝ) / N) := by
  by_cases hT : T = 0
  · subst T
    have hzero (m : ℕ) : rootSequence 0 m = 0 := by
      have hm : (1 : ℝ) / (m + 1 : ℕ) ≠ 0 := by positivity
      rw [rootSequence, rank_power_zero (m + 1) (by omega), Nat.cast_zero, Real.zero_rpow hm]
    refine ⟨0, ?_, fun N hN ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
    have heq : rootSequence 0 = fun _ ↦ 0 := funext hzero
    rw [heq]
    exact tendsto_const_nhds
  let u (N : ℕ) := Real.log (tensorRank (power T N) : ℝ)
  have hpos (N : ℕ) : 0 < (tensorRank (power T N) : ℝ) :=
    Nat.cast_pos.mpr (rank_pos (power_ne_zero hT N))
  have hs : Subadditive u := by
    intro N M
    have hm : (tensorRank (power T (N + M)) : ℝ) ≤
        (tensorRank (power T N) : ℝ) * (tensorRank (power T M) : ℝ) := by
      exact_mod_cast tensorRank_power_add_le T N M
    have he := Real.log_le_log (hpos (N + M)) hm
    rw [Real.log_mul (hpos N).ne' (hpos M).ne'] at he
    exact he
  have hbb : BddBelow (Set.range fun N : ℕ ↦ u N / (N : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hr : (1 : ℝ) ≤ (tensorRank (power T N) : ℝ) := by
      exact_mod_cast rank_pos (power_ne_zero hT N)
    exact div_nonneg (Real.log_nonneg hr) (Nat.cast_nonneg _)
  have hroot (N : ℕ) : (tensorRank (power T N) : ℝ) ^ ((1 : ℝ) / N) = Real.exp (u N / N) := by
    rw [Real.rpow_def_of_pos (hpos N)]
    simp [u, div_eq_mul_inv, mul_comm]
  refine ⟨Real.exp hs.lim, ?_, fun N hN ↦ ?_⟩
  · have ht := Real.continuous_exp.continuousAt.tendsto.comp
      ((hs.tendsto_lim hbb).comp (tendsto_add_atTop_nat 1))
    have heq : rootSequence T = fun m ↦ Real.exp (u (m + 1) / (m + 1 : ℕ)) :=
      funext fun m ↦ hroot (m + 1)
    simpa only [Function.comp_def, heq] using ht
  · rw [hroot]
    exact Real.exp_le_exp.mpr (hs.lim_le_div hbb hN.ne')

theorem rootSequence_tendsto (T : Tensor) : ∃ R : ℝ, Tendsto (rootSequence T) atTop (nhds R) := by
  obtain ⟨R, hr, _⟩ := exists_root_limit_le_power T
  exact ⟨R, hr⟩

/-- A certified upper bound at any one positive power gives a sublevel certificate. -/
theorem mem_sublevel_of_power_rank_le {T : Tensor} {N r : ℕ} {threshold : ℝ}
    (hN : 0 < N) (h : HasRankLE (power T N) r)
    (hbound : (r : ℝ) ^ ((1 : ℝ) / N) ≤ threshold) : T ∈ sublevel threshold := by
  obtain ⟨R, hR, hfinite⟩ := exists_root_limit_le_power T
  have hr : (tensorRank (power T N) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast rank_le_of_hasRankLE h
  have hroot := Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity : 0 ≤ (1 : ℝ) / N)
  exact ⟨R, hR, (hfinite N hN).trans (hroot.trans hbound)⟩

/-- A one-copy rank decomposition gives the same bound for the grouped rank limit. -/
theorem mem_sublevel_of_rank_le {T : Tensor} {r : ℕ} {threshold : ℝ} (h : HasRankLE T r)
    (hbound : (r : ℝ) ≤ threshold) : T ∈ sublevel threshold := by
  apply mem_sublevel_of_power_rank_le (N := 1) (by decide) _ (by simpa using hbound)
  obtain ⟨a, b, c, d, he⟩ := h
  refine ⟨fun i w ↦ a i (w 0), fun i w ↦ b i (w 0), fun i w ↦ c i (w 0), fun i w ↦ d i (w 0), ?_⟩
  intro x
  simpa only [power, Fin.prod_univ_one] using he (x.1 0, x.2.1 0, x.2.2.1 0, x.2.2.2 0)

end

end NLA.TR23

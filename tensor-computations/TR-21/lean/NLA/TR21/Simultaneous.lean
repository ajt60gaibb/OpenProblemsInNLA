import NLA.TR21.Weights

/-! Section 5.5. A simultaneous estimate for all dyadic test vectors and scales. -/

open Finset MeasureTheory

namespace NLA.Statements.TR21

variable {r L N : ℕ} {n : Fin r → ℕ} {R : ℝ}

/-- With L = ⌈log₄ N⌉ + 1, indices in Fin L give precisely the scales
1, 2, ..., 2^⌈log₂ √N⌉. The groups have one more index, k = 0, ..., L. -/
noncomputable def gridScale (a : Fin L) : ℝ := (2 : ℝ) ^ a.val

/-- Sₖ(x,s), with the tuple x encoded by its signed dyadic levels. -/
noncomputable def groupSum (t : Tensor r n) (e : DyadicEncoding n L) (s : ℝ)
    (k : Fin (L + 1)) : ℝ :=
  ∑ i, clipAt (dyadic k.val ^ 2) (t i * (patternProduct k.val (patternPrefix e k) i / s))

private noncomputable def penalty (R : ℝ) (N : ℕ) : ℝ :=
  (R + 5) * Real.log (2 * N)

private noncomputable def common (r N : ℕ) (k : Fin (L + 1)) : ℝ :=
  3 * ((r : ℝ) * N) * (1 / 16 : ℝ) ^ levelMultiplicity k

-- The term -log(weight) is (log 16) Hₖ, by neg_log_patternWeight.
private noncomputable def badGroup (N : ℕ) (R σ2 : ℝ)
    (a : Fin L) (k : Fin (L + 1)) : Set (Tensor r n) :=
  ⋃ p : Pattern (Position n) k.val,
    {t | 64 * (N : ℝ) *
          (∑ i, (patternProduct k.val p i / gridScale a) ^ 2 * σ2) +
        levelWeight k * (common r N k + penalty R N - Real.log (patternWeight L k.val p)) <
      |∑ i, clipAt (dyadic k.val ^ 2) (t i * (patternProduct k.val p i / gridScale a))|}

private noncomputable def badEvent (n : Fin r → ℕ) (L N : ℕ) (R σ2 : ℝ) :
    Set (Tensor r n) :=
  ⋃ a : Fin L, ⋃ k : Fin (L + 1), badGroup N R σ2 a k

private theorem measurableSet_badEvent (σ2 : ℝ) :
    MeasurableSet (badEvent n L N R σ2) := by
  unfold badEvent badGroup
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro p
  apply measurableSet_lt measurable_const
  apply continuous_abs.measurable.comp
  apply Finset.measurable_sum
  intro i _
  exact (measurable_clipAt _).comp (by fun_prop)

/-- Both index sets have at most 2N members. The five spare powers in tₚ
give a strict inequality even after the two union bounds. -/
private theorem union_cost_lt (hN : 2 ≤ N) (hR : 0 < R)
    (hL : L + 1 ≤ 2 * N) :
    (L : ℝ) * ((L + 1 : ℕ) * (2 * Real.exp (-penalty R N))) < (N : ℝ) ^ (-R) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have h2 : 0 < 2 * (N : ℝ) := by positivity
  have he : Real.exp (-penalty R N) =
      (2 * (N : ℝ)) ^ (-R) * ((2 * (N : ℝ)) ^ (5 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg h2.le, ← Real.rpow_add h2, Real.rpow_def_of_pos h2]
    unfold penalty
    push_cast
    congr 1
    ring
  have hp : (2 * (N : ℝ)) ^ (-R) ≤ (N : ℝ) ^ (-R) := by
    exact Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (neg_nonpos.mpr hR.le)
  have hL' : ((L + 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≤ 2 * N := by exact_mod_cast (show L ≤ 2 * N by omega)
  have hc : 2 < (2 * (N : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (4 : ℝ) ≤ 2 * N) 3
    linarith
  rw [he]
  calc
    _ ≤ (2 * (N : ℝ)) * (2 * (N : ℝ) * (2 * ((N : ℝ)^(-R) * ((2 * (N : ℝ))^5)⁻¹))) := by
      gcongr
    _ = (N : ℝ)^(-R) * (2 / (2 * (N : ℝ))^3) := by field_simp
    _ < _ := mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr hc)

private theorem badEvent_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : SymmetricLaw μ) (hsecond : Integrable (fun z : ℝ ↦ z ^ 2) μ)
    (hN : 2 ≤ N) (hnN : ∀ j, n j ≤ N) (hR : 0 < R) (hL : L + 1 ≤ 2 * N)
    (hdepth : (4 : ℝ)^L ≤ 16 * N) :
    (TensorLaw r n μ).real (badEvent n L N R (∫ z, z ^ 2 ∂μ)) < (N : ℝ) ^ (-R) := by
  let P := TensorLaw r n μ
  have : IsProbabilityMeasure P := by unfold P TensorLaw; infer_instance
  let σ2 := ∫ z : ℝ, z ^ 2 ∂μ
  have hcard : (Fintype.card (Position n) : ℝ) ≤ (r : ℝ) * N := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    simpa using sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ ↦
      show (Fintype.card (Fin (n j)) : ℝ) ≤ (N : ℝ) by simpa using (Nat.cast_le (α := ℝ)).mpr (hnN j))
  have hgroup (a : Fin L) (k : Fin (L + 1)) :
      P.real (badGroup N R σ2 a k) ≤ 2 * Real.exp (-penalty R N) := by
    unfold badGroup P TensorLaw
    simpa only [σ2, levelWeight, common, levelMultiplicity, mul_comm] using
      (measure_bad_patterns_le L k.val (by omega : k.val ≤ L) hμ hsecond
        (u := dyadic k.val ^ 2) (pow_pos (dyadic_pos _) 2)
        (fun p i ↦ patternProduct k.val p i / gridScale a) (penalty R N) hcard (variancePenalty_le hdepth k))
  unfold badEvent
  refine lt_of_le_of_lt ?_ (union_cost_lt hN hR hL)
  refine (measureReal_iUnion_fintype_le (μ := P) _).trans ?_
  have aux (a : Fin L) : P.real (⋃ k : Fin (L + 1), badGroup N R σ2 a k) ≤
      ((L + 1 : ℕ) : ℝ) * (2 * Real.exp (-penalty R N)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simpa using sum_le_sum (s := (univ : Finset (Fin (L + 1)))) (fun k _ ↦ hgroup a k)
  simpa using sum_le_sum (s := (univ : Finset (Fin L))) (fun a _ ↦ aux a)

/-- The constant in Theorem 2. -/
noncomputable def groupConstant (r : ℕ) (R : ℝ) : ℝ :=
  64 + 2 * r * Real.log 16 + 4 * r + 2 * (R + 5) * Real.log 4

theorem groupConstant_ge (r : ℕ) (hR : 0 < R) : 64 ≤ groupConstant r R := by
  have h₁ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)
  have h₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  unfold groupConstant
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (by positivity)) (by positivity)) (by positivity)

/-- The event quantified over the whole net and the entire deterministic grid.
No choice of the random scale has been made here. -/
def Simultaneous (n : Fin r → ℕ) (L N : ℕ) (R σ2 : ℝ) : Set (Tensor r n) :=
  {t | ∀ e : DyadicEncoding n L, BallVectors (encodedVectors e) → ∀ a : Fin L,
    (∑ k, |groupSum t e (gridScale a) k|) ≤
      groupConstant r R * (1 + N * σ2 / gridScale a ^ 2)}

theorem measurableSet_simultaneous (σ2 : ℝ) :
    MeasurableSet (Simultaneous n L N R σ2) := by
  unfold Simultaneous
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro e
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro a
  apply measurableSet_le _ measurable_const
  apply Finset.measurable_sum
  intro k _
  apply continuous_abs.measurable.comp
  unfold groupSum
  apply Finset.measurable_sum
  intro i _
  exact (measurable_clipAt _).comp (by fun_prop)

private theorem simultaneous_of_good {σ2 : ℝ} (hσ : 0 ≤ σ2) {t : Tensor r n}
    (hr : 0 < r) (hR : 0 < R) (hN2 : 2 ≤ N)
    (hN : (N : ℝ) ≤ (4 : ℝ)^L)
    (ht : t ∉ badEvent n L N R σ2) : t ∈ Simultaneous n L N R σ2 := by
  classical
  intro e he a
  let x := encodedVectors e
  let s := gridScale a
  let Y (k : Fin (L + 1)) (i : TensorIndex r n) :=
    clipAt (dyadic k.val ^ 2) (t i * (patternProduct k.val (patternPrefix e k) i / s))
  let V (k : Fin (L + 1)) := ∑ i, (patternProduct k.val (patternPrefix e k) i / s) ^ 2 * σ2
  have hk (k : Fin (L + 1)) : |∑ i, Y k i| ≤ 64 * (N : ℝ) * V k +
      levelWeight k * (common r N k + penalty R N - Real.log (patternWeight L k.val (patternPrefix e k))) := by
    apply le_of_not_gt
    intro h
    apply ht
    exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨patternPrefix e k, h⟩⟩⟩
  have hV : ∑ k, V k ≤ σ2 / s ^ 2 := by
    have hv : (∑ k, V k) =
        ((∑ k : Fin (L + 1), ∑ i : TensorIndex r n,
          patternProduct k.val (patternPrefix e k) i ^ 2) * σ2) / s ^ 2 := by
      simp only [sum_mul, sum_div, V, div_pow, div_mul_eq_mul_div]
    rw [hv]
    have heq : (∑ k : Fin (L + 1), ∑ i : TensorIndex r n,
        patternProduct k.val (patternPrefix e k) i ^ 2) =
        ∑ i, coordinateProduct x i ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_patternProduct_sq hr e i
    have hprod : ∑ i : TensorIndex r n, coordinateProduct x i ^ 2 ≤ 1 := by
      rw [sum_coordinateProduct_sq]
      exact prod_le_one (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (fun j _ ↦ he j)
    rw [← heq] at hprod
    have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hσ) (sq_nonneg s)
    simpa only [one_mul] using hb
  -- The four terms in Section 5.5, before imposing any lower bound on s.
  have hvar : (∑ k, 64 * (N : ℝ) * V k) ≤ 64 * (N * σ2 / s ^ 2) := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 64 * N)).trans_eq ?_
    ring
  have hpattern := sum_pattern_penalty_le e he
  have hcommon : (∑ k : Fin (L + 1), levelWeight k * common r N k) ≤ 4 * (r : ℝ) :=
    sum_common_penalty_le r hN
  have hpen : (∑ k : Fin (L + 1), levelWeight k * penalty R N) ≤
      2 * (R + 5) * Real.log 4 := by
    have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hlog : Real.log (2 * N) ≤ ((L + 1 : ℕ) : ℝ) * Real.log 4 := by
      rw [← Real.log_pow, pow_succ]
      exact Real.log_le_log (by positivity) (by linarith)
    have hp : 0 ≤ penalty R N := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (sum_levelWeight_le L) hp).trans ?_
    unfold penalty
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog
      (by positivity : 0 ≤ R + 5)) (by positivity : (0 : ℝ) ≤ 2 / (L + 1 : ℕ))).trans_eq ?_
    field_simp
  change (∑ k, |∑ i, Y k i|) ≤ groupConstant r R * (1 + N * σ2 / s ^ 2)
  refine (sum_le_sum fun k _ ↦ hk k).trans ?_
  simp_rw [sub_eq_add_neg, mul_add, sum_add_distrib]
  have hcoef := mul_le_mul_of_nonneg_right (groupConstant_ge r hR)
    (show 0 ≤ (N : ℝ) * σ2 / s ^ 2 by positivity)
  unfold groupConstant at *
  linarith only [hvar, hpattern, hcommon, hpen, hcoef]

/-- Theorem 2. With probability strictly greater than 1 − N⁻ᴿ, for all
dyadic x and all scales s, ∑ₖ |Sₖ(x,s)| ≤ C(r,R) (1 + Nσ²/s²). -/
theorem simultaneous_group_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hR : 0 < R) (hμ : SymmetricLaw μ) (hbdd : ∀ᵐ z ∂μ, |z| ≤ 1)
    (hr : 0 < r) (hn : ∀ j, 2 ≤ n j) :
    let N := (univ : Finset (Fin r)).sup n
    let L := Nat.clog 4 N + 1
    1 - (N : ℝ) ^ (-R) <
      (TensorLaw r n μ).real (Simultaneous n L N R (∫ z, z ^ 2 ∂μ)) := by
  classical
  let P := TensorLaw r n μ
  have : IsProbabilityMeasure P := by unfold P TensorLaw; infer_instance
  let N := (univ : Finset (Fin r)).sup n
  let L := Nat.clog 4 N + 1
  let σ2 := ∫ z : ℝ, z ^ 2 ∂μ
  have hnN (j : Fin r) : n j ≤ N := le_sup (mem_univ j)
  have hN2 : 2 ≤ N := (hn ⟨0, hr⟩).trans (hnN ⟨0, hr⟩)
  have hN : (N : ℝ) ≤ (4 : ℝ)^L := by
    have h := Nat.le_pow_clog (by decide : 1 < 4) N
    rw [show L = Nat.clog 4 N + 1 from rfl, pow_succ]
    have h' : (N : ℝ) ≤ (4 : ℝ)^Nat.clog 4 N := by exact_mod_cast h
    nlinarith only [h', show 0 ≤ (4 : ℝ)^Nat.clog 4 N by positivity]
  have hL : (4 : ℝ)^L ≤ 16 * N := by
    have hc : 0 < Nat.clog 4 N := Nat.clog_pos (by decide) (by omega)
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 4) (show 1 < N by omega)
    have h' : (4 : ℝ)^(Nat.clog 4 N - 1) < N := by exact_mod_cast h
    have hshift : L = (Nat.clog 4 N - 1) + 2 := by dsimp [L]; omega
    rw [hshift, pow_add]
    nlinarith
  have hsecond : Integrable (fun z : ℝ ↦ z ^ 2) μ :=
    Integrable.of_mem_Icc 0 ((1 : ℝ) ^ 2) (by fun_prop) (hbdd.mono fun z hz ↦
      ⟨sq_nonneg _, by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2⟩)
  have hσ : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsize : L + 1 ≤ 2 * N := by
    have hclog : Nat.clog 4 N ≤ N := Nat.clog_le_of_le_pow
      ((show N < 2 ^ N from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) N))
    unfold L
    omega
  have hbad : P.real (badEvent n L N R σ2) < (N : ℝ) ^ (-R) :=
    badEvent_bound hμ hsecond hN2 hnN hR hsize hL
  have hgood : 1 - (N : ℝ)^(-R) < P.real (badEvent n L N R σ2)ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_badEvent _)]
    exact sub_lt_sub_left hbad 1
  exact hgood.trans_le (measureReal_mono (fun _ ht ↦
    simultaneous_of_good hσ hr hR hN2 hN ht))

end NLA.Statements.TR21

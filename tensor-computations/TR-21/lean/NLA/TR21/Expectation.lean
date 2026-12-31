import NLA.TR21.BoundedTail

/-! The expectation part of Theorem 1 and the comparison of fibre maxima
in Lemma 1. -/

open Finset MeasureTheory

namespace NLA.Statements.TR21

variable {r N : ℕ} {n : Fin r → ℕ}

/-- Cauchy–Schwarz against the unit tensor product. -/
theorem injectiveNorm_le_frobenius (hn : ∀ j, 0 < n j) (t : Tensor r n) :
    InjectiveNorm t ≤ Real.sqrt (∑ i, t i ^ 2) := by
  apply injectiveNorm_le hn
  intro x hx
  change |∑ i, t i * coordinateProduct x i| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ |t i|) (fun i ↦ |coordinateProduct x i|)
  unfold UnitVectors at hx
  simpa only [sq_abs, sum_coordinateProduct_sq, hx, prod_const_one, Real.sqrt_one, mul_one] using h

theorem frobenius_le_of_bounded {t : Tensor r n} {b : ℝ} (hb : 0 ≤ b)
    (hnN : ∀ j, n j ≤ N) (ht : ∀ i, |t i| ≤ b) :
    Real.sqrt (∑ i, t i ^ 2) ≤ b * (N : ℝ)^((r : ℝ) / 2) := by
  have hCard : (Fintype.card (TensorIndex r n) : ℝ) ≤ (N : ℝ)^r := by
    simp only [TensorIndex, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    have hh : (∏ j : Fin r, (n j : ℝ)) ≤ ∏ _ : Fin r, (N : ℝ) :=
      prod_le_prod (fun _ _ ↦ by positivity) (fun j _ ↦ by exact_mod_cast hnN j)
    simpa using hh
  have hsq : ∑ i, t i ^ 2 ≤ (Fintype.card (TensorIndex r n) : ℝ) * b ^ 2 := by
    simpa only [sq_abs, sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (ht i) 2)
  refine (Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_right hCard (sq_nonneg _)))).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb, mul_comm, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by positivity)]
  ring_nf

noncomputable def expectationConstant (r : ℕ) : ℝ := tailConstant r (r + 1 : ℝ) + 1

theorem expectationConstant_pos (r : ℕ) : 0 < expectationConstant r :=
  add_pos (tailConstant_pos r (by positivity)) zero_lt_one

/-- Theorem 1, expectation bound. Integrate separately on the good event and
its complement, taking R = r + 1 and using the Frobenius bound on the latter. -/
theorem bounded_expectedInjectiveNorm_le_of_expected_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : SymmetricLaw μ) {b : ℝ} (hb : 0 ≤ b) (hbdd : ∀ᵐ z ∂μ, |z| ≤ b)
    (hr : 0 < r) (hn : ∀ j, 2 ≤ n j) :
    let N := (univ : Finset (Fin r)).sup n
    ExpectedInjectiveNorm r n μ ≤ expectationConstant r *
      (b + Real.sqrt ((N : ℝ) * ∫ z, z ^ 2 ∂μ) +
        ∫ t : Tensor r n, (⨆ j, FiberMaximum t j) ∂TensorLaw r n μ) := by
  classical
  dsimp only
  let P := TensorLaw r n μ
  have : IsProbabilityMeasure P := by unfold P TensorLaw; infer_instance
  let N := (univ : Finset (Fin r)).sup n
  let σ2 := ∫ z : ℝ, z ^ 2 ∂μ
  let R := (r : ℝ) + 1
  have hR : 0 < R := by unfold R; positivity
  let C := tailConstant r R
  let f (t : Tensor r n) := b + Real.sqrt ((N : ℝ) * σ2) + (⨆ j, FiberMaximum t j)
  let B := {t : Tensor r n | C * f t < InjectiveNorm t}
  have hn0 (j : Fin r) : 0 < n j := (by norm_num : 0 < 2).trans_le (hn j)
  have hnN (j : Fin r) : n j ≤ N := le_sup (mem_univ j)
  have hN2 : 2 ≤ N := (hn ⟨0, hr⟩).trans (hnN ⟨0, hr⟩)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hval : Integrable (fun z : ℝ ↦ z) μ :=
    Integrable.of_mem_Icc (-b) b (by fun_prop) (hbdd.mono fun _ h ↦ abs_le.mp h)
  have hint : Integrable InjectiveNorm P := integrable_injectiveNorm hn0 hval
  have hB : MeasurableSet B := measurableSet_lt (measurable_const.mul (measurable_const.add
    (Measurable.iSup fun j ↦ (continuous_fiberMaximum (n := n) j).measurable)))
    continuous_injectiveNorm.measurable
  have hprob : P.real B ≤ (N : ℝ)^(-R) := bounded_injectiveNorm_tail_le hR hμ hb hbdd hr hn
  have hbad : (∫ t in B, InjectiveNorm t ∂P) ≤ b := by
    let M := b * (N : ℝ)^((r : ℝ) / 2)
    have hM : 0 ≤ M := by unfold M; positivity
    have hbound : InjectiveNorm ≤ᵐ[P] fun _ ↦ M := by
      filter_upwards [ae_tensor_entries_bounded (n := n) hbdd] with t ht
      exact (injectiveNorm_le_frobenius hn0 t).trans (frobenius_le_of_bounded hb hnN ht)
    refine (setIntegral_mono_ae hint.integrableOn (integrable_const M).integrableOn hbound).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hprob hM).trans ?_
    calc
      _ = b * (N : ℝ)^((r : ℝ) / 2 - R) := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith : 0 < (N : ℝ))]
        unfold M
        ring
      _ ≤ b := mul_le_of_le_one_right hb (Real.rpow_le_one_of_one_le_of_nonpos hN
        (by unfold R; linarith [show (0 : ℝ) ≤ r by positivity]))
  have hmaxInt := integrable_iSup_fiberMaximum hr hn0 hval
  have hfInt : Integrable f P := (integrable_const _).add hmaxInt
  have hmain : Integrable (fun t ↦ C * f t) P := hfInt.const_mul C
  have hf (t : Tensor r n) : b ≤ f t := le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (iSup_fiberMaximum_nonneg hr hn0 t)
  have hgood : (∫ t in Bᶜ, InjectiveNorm t ∂P) ≤ C * ∫ t, f t ∂P := by
    refine (setIntegral_mono_on hint.integrableOn hmain.integrableOn hB.compl
      (fun _ ht ↦ le_of_not_gt ht)).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_le_integral hmain (Filter.Eventually.of_forall fun t ↦
      mul_nonneg (tailConstant_pos r hR).le (hb.trans (hf t)))
  have hbmean : b ≤ ∫ t, f t ∂P := by
    simpa using integral_mono (integrable_const b) hfInt hf
  have hMean : (∫ t, f t ∂P) = b + Real.sqrt ((N : ℝ) * σ2) +
      ∫ t : Tensor r n, (⨆ j, FiberMaximum t j) ∂P := by
    unfold f
    rw [integral_add (integrable_const _) hmaxInt, integral_const, probReal_univ, one_smul]
  change (∫ t, InjectiveNorm t ∂P) ≤ (C + 1) *
    (b + Real.sqrt ((N : ℝ) * σ2) + ∫ t : Tensor r n, (⨆ j, FiberMaximum t j) ∂P)
  rw [← integral_add_compl hB hint, ← hMean, add_mul, one_mul, add_comm (C * _)]
  exact add_le_add (hbad.trans hbmean) hgood

/-- Lemma 1. Taking the maximum inside the expectation costs at most r. -/
theorem expected_max_le_fiberScale {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hr : 0 < r) (hn : ∀ j, 0 < n j) (hval : Integrable (fun z : ℝ ↦ z) μ) :
    (∫ t : Tensor r n, (⨆ j, FiberMaximum t j) ∂TensorLaw r n μ) ≤
      (r : ℝ) * FiberScale r n μ := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hsumInt := integrable_finsetSum univ fun j _ ↦ integrable_fiberMaximum hn hval j
  refine (integral_mono (integrable_iSup_fiberMaximum hr hn hval) hsumInt (fun t ↦ ?_)).trans ?_
  · exact ciSup_le fun j ↦ single_le_sum (fun k _ ↦ fiberMaximum_nonneg hn t k) (mem_univ j)
  · rw [integral_finsetSum univ fun j _ ↦ integrable_fiberMaximum hn hval j]
    simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin r)))
      (fun j _ ↦ integral_fiberMaximum_le_fiberScale (n := n) μ j)

theorem bounded_expectedInjectiveNorm_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : SymmetricLaw μ) {b : ℝ} (hb : 0 ≤ b) (hbdd : ∀ᵐ z ∂μ, |z| ≤ b)
    (hr : 0 < r) (hn : ∀ j, 2 ≤ n j) :
    let N := (univ : Finset (Fin r)).sup n
    ExpectedInjectiveNorm r n μ ≤ expectationConstant r *
      (b + Real.sqrt ((N : ℝ) * ∫ z, z ^ 2 ∂μ) + (r : ℝ) * FiberScale r n μ) := by
  have hn0 (j : Fin r) : 0 < n j := (by norm_num : 0 < 2).trans_le (hn j)
  have hval : Integrable (fun z : ℝ ↦ z) μ :=
    Integrable.of_mem_Icc (-b) b (by fun_prop) (hbdd.mono fun _ h ↦ abs_le.mp h)
  refine (bounded_expectedInjectiveNorm_le_of_expected_max hμ hb hbdd hr hn).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right (expected_max_le_fiberScale hr hn0 hval) _)
    (expectationConstant_pos r).le

end NLA.Statements.TR21

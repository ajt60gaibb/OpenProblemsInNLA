import NLA.TR21.Simultaneous
import NLA.TR21.Symmetrization

/-! Section 5.6. Choose the scale after observing the tensor, extend the
bound from the dyadic net, and undo the normalisation by the entry cutoff. -/

open Finset MeasureTheory

namespace NLA.Statements.TR21

variable {r L N : ℕ} {n : Fin r → ℕ} {R : ℝ}

/-- The first scale in the grid above A belongs to [A, 2A). -/
private theorem exists_gridScale {A : ℝ} (hA : 1 ≤ A) (hmax : A ≤ (2 : ℝ)^L) :
    ∃ a : Fin (L + 1), A ≤ gridScale a ∧ gridScale a < 2 * A := by
  classical
  have ha : ∃ a : ℕ, a ≤ L ∧ A ≤ (2 : ℝ)^a := ⟨L, le_rfl, hmax⟩
  have hx := Nat.find_spec ha
  let a : Fin (L + 1) := ⟨Nat.find ha, Nat.lt_succ_of_le hx.1⟩
  refine ⟨a, hx.2, ?_⟩
  change (2 : ℝ)^Nat.find ha < 2 * A
  by_cases hz : Nat.find ha = 0
  · rw [hz, pow_zero]
    linarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hmin := Nat.find_min ha (show j < Nat.find ha by omega)
    have hp : (2 : ℝ)^j < A := lt_of_not_ge (fun h ↦ hmin ⟨by omega, h⟩)
    rw [hj, pow_succ]
    linarith

private theorem fiberMaximum_le_dimension {t : Tensor r n} {b : ℝ}
    (hn : ∀ j, 0 < n j) (hnN : ∀ j, n j ≤ N) (hb : 0 ≤ b)
    (ht : ∀ i, |t i| ≤ b) (j : Fin r) :
    FiberMaximum t j ≤ b * Real.sqrt N := by
  apply fiberMaximum_le hn
  unfold FiberNorm
  intro i
  calc
    _ ≤ Real.sqrt ((N : ℝ) * b ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hh : (∑ a : Fin (n j), t (Function.update i j a) ^ 2) ≤
          ∑ _ : Fin (n j), b ^ 2 := by
        apply sum_le_sum
        intro a _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht (Function.update i j a)) 2
      refine hh.trans ?_
      simpa [nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (show (n j : ℝ) ≤ N from by exact_mod_cast hnN j) (sq_nonneg b)
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb, mul_comm]

/-- Lemma 3, in terms of the maximum Φ over all modes. -/
theorem sum_heavy_le_max {t : Tensor r n} {x : ModeVectors n} {s : ℝ}
    (hn : ∀ j, 0 < n j) (hx : BallVectors x) (hs : 0 < s) :
    ∑ i, |t i * coordinateProduct x i / s - lightEntry t x s i| ≤
      r * (⨆ j, FiberMaximum t j) ^ 2 / s ^ 2 := by
  refine (sum_heavy_le hn hx hs).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have h (j : Fin r) : FiberMaximum t j ≤ ⨆ k, FiberMaximum t k :=
    le_ciSup (Set.finite_range _).bddAbove j
  simpa using sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ ↦
    pow_le_pow_left₀ (fiberMaximum_nonneg hn t j) (h j) 2)

/-- The two contributions for every x and s, before choosing the scale. -/
private theorem contraction_split_le {t : Tensor r n} {σ2 : ℝ} (hr : 0 < r)
    (hn : ∀ j, 0 < n j) (ht : t ∈ Simultaneous n L N R σ2) (a : Fin L)
    (e : DyadicEncoding n L) (he : BallVectors (encodedVectors e)) :
    |Contraction t (encodedVectors e)| / gridScale a ≤
      r * (⨆ j, FiberMaximum t j) ^ 2 / gridScale a ^ 2 +
      groupConstant r R * (1 + N * σ2 / gridScale a ^ 2) := by
  let s := gridScale a
  let x := encodedVectors e
  have hs : 0 < s := by unfold s gridScale; positivity
  have hsum : (∑ i, lightEntry t x s i) = ∑ k, groupSum t e s k := by
    unfold groupSum
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ (sum_clip_patternProduct_eq_lightEntry hr e t s i).symm
  have hlight : |∑ i, lightEntry t x s i| ≤ groupConstant r R * (1 + N * σ2 / s ^ 2) := by
    rw [hsum]
    exact (abs_sum_le_sum_abs _ _).trans (ht e he a)
  have heq : Contraction t x / s =
      (∑ i, (t i * coordinateProduct x i / s - lightEntry t x s i)) +
        ∑ i, lightEntry t x s i := by
    rw [sum_sub_distrib, sub_add_cancel]
    simp only [Contraction, coordinateProduct, sum_div]
  change |Contraction t x| / s ≤ _
  rw [← abs_of_pos hs, ← abs_div, heq]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_heavy_le_max hn he hs)) hlight)

/-- The factor 2 comes from rounding A up to the next dyadic scale. -/
noncomputable def tailConstant (r : ℕ) (R : ℝ) : ℝ :=
  netFactor ^ r * (2 * ((r : ℝ) + 2 * groupConstant r R))

theorem tailConstant_pos (r : ℕ) (hR : 0 < R) : 0 < tailConstant r R := by
  have hC : 0 < groupConstant r R := lt_of_lt_of_le (by norm_num) (groupConstant_ge r hR)
  have hf := netFactor_pos
  unfold tailConstant
  positivity

private theorem unit_injectiveNorm_le {σ2 : ℝ} (hσ : 0 ≤ σ2) (hσ1 : σ2 ≤ 1)
    {t : Tensor r n} (hR : 0 < R) (hr : 0 < r) (hn : ∀ j, 0 < n j)
    (hnN : ∀ j, n j ≤ N) (ht : t ∈ Simultaneous n (Nat.clog 4 N + 1) N R σ2)
    (hbounded : ∀ i, |t i| ≤ 1) :
    InjectiveNorm t ≤ tailConstant r R * (1 + Real.sqrt ((N : ℝ) * σ2) +
      (⨆ j, FiberMaximum t j)) := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let φ := ⨆ j, FiberMaximum t j
  let d := Real.sqrt ((N : ℝ) * σ2)
  let A := max 1 (max d φ)
  have hd : d ≤ Real.sqrt N := Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) hσ1)
  have hφ : φ ≤ Real.sqrt N := by
    apply ciSup_le
    intro j
    simpa using fiberMaximum_le_dimension hn hnN (by norm_num : (0 : ℝ) ≤ 1) hbounded j
  have hpow : Real.sqrt N ≤ (2 : ℝ) ^ Nat.clog 4 N := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [pow_right_comm, show (2 : ℝ)^2 = 4 by norm_num]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 4) N
  have hA : 1 ≤ A := le_max_left _ _
  have hmax : A ≤ (2 : ℝ)^Nat.clog 4 N :=
    max_le (one_le_pow₀ (by norm_num)) ((max_le hd hφ).trans hpow)
  obtain ⟨a, ha, ha2⟩ := exists_gridScale hA hmax
  let s := gridScale a
  have hs : 0 < s := zero_lt_one.trans_le (hA.trans ha)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hφ0 : 0 ≤ φ := iSup_fiberMaximum_nonneg hr hn t
  have hds : d ≤ s := ((le_max_left d φ).trans (le_max_right 1 _)).trans ha
  have hφs : φ ≤ s := ((le_max_right d φ).trans (le_max_right 1 _)).trans ha
  have hvar : (N : ℝ) * σ2 / s ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < s ^ 2), one_mul]
    exact (Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ) * σ2)).symm.trans_le
      (pow_le_pow_left₀ hd0 hds 2)
  have hh : (r : ℝ) * φ ^ 2 / s ^ 2 ≤ r := by
    rw [div_le_iff₀ (by positivity : 0 < s ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ0 hφs 2) (by positivity)
  have hC : 0 < groupConstant r R := lt_of_lt_of_le (by norm_num) (groupConstant_ge r hR)
  have hAsum : A ≤ 1 + d + φ := max_le (by linarith) (max_le (by linarith) (by linarith))
  unfold tailConstant
  rw [mul_assoc (netFactor ^ r)]
  apply injectiveNorm_le_of_dyadic (L := Nat.clog 4 N + 1) hn (fun j ↦
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN j) (sq_nonneg _)).trans (dyadic_depth N))
  intro x hx
  obtain ⟨e, rfl⟩ := exists_encoding x hx
  have he : BallVectors (encodedVectors e) := fun j ↦ (hx j).1
  have hscaled : |Contraction t (encodedVectors e)| / s ≤ (r : ℝ) + 2 * groupConstant r R := by
    refine (contraction_split_le hr hn ht a e he).trans (add_le_add hh ?_)
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by change 1 + (N : ℝ) * σ2 / s ^ 2 ≤ 2; linarith) hC.le
  refine ((div_le_iff₀ hs).mp hscaled).trans ?_
  have hs' : s ≤ 2 * (1 + d + φ) :=
    ha2.le.trans (mul_le_mul_of_nonneg_left hAsum (by norm_num))
  refine (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ (r : ℝ) + 2 * groupConstant r R)).trans_eq ?_
  change _ = 2 * ((r : ℝ) + 2 * groupConstant r R) * (1 + d + φ)
  ring

/-- Divide each entry by b. The common law and the product law scale together. -/
noncomputable def normalizeTensor (b : ℝ) (t : Tensor r n) : Tensor r n :=
  fun i ↦ t i / b

private theorem normalize_preserving (n : Fin r → ℕ) (b : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (normalizeTensor (n := n) b) (TensorLaw r n μ)
      (TensorLaw r n (μ.map (fun z ↦ z / b))) := by
  refine ⟨by unfold normalizeTensor; fun_prop, ?_⟩
  unfold TensorLaw normalizeTensor
  exact Measure.pi_map_pi (f := fun (_ : TensorIndex r n) (z : ℝ) ↦ z / b)
    (fun _ ↦ Measurable.aemeasurable (by fun_prop))

private theorem restore_scale {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hr : 0 < r) (hn : ∀ j, 0 < n j) (t : Tensor r n) {D : ℝ}
    (h : InjectiveNorm (normalizeTensor b t) ≤ C *
      (1 + D / b + (⨆ j, FiberMaximum (normalizeTensor b t) j))) :
    InjectiveNorm t ≤ C * (b + D + (⨆ j, FiberMaximum t j)) := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hφ : (⨆ j, FiberMaximum (normalizeTensor b t) j) ≤
      (⨆ j, FiberMaximum t j) / b := by
    apply ciSup_le
    intro j
    apply fiberMaximum_le hn
    intro i
    have hscale : FiberNorm (normalizeTensor b t) j i = FiberNorm t j i / b := by
      simp only [FiberNorm, normalizeTensor, div_pow, ← sum_div,
        Real.sqrt_div (sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hb.le]
    rw [hscale]
    exact div_le_div_of_nonneg_right ((fiberNorm_le_fiberMaximum t j i).trans
      (le_ciSup (Set.finite_range _).bddAbove j)) hb.le
  apply injectiveNorm_le hn
  intro x hx
  have hscale : Contraction (normalizeTensor b t) x = Contraction t x / b := by
    simp only [Contraction, normalizeTensor, div_mul_eq_mul_div, sum_div]
  have htest := (abs_contraction_le_injectiveNorm (normalizeTensor b t) hx).trans h
  rw [hscale, abs_div, abs_of_pos hb] at htest
  refine ((div_le_iff₀ hb).mp htest).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hφ _) hC) hb.le).trans_eq ?_
  field_simp

theorem ae_tensor_entries_bounded {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ}
    (hbdd : ∀ᵐ z ∂μ, |z| ≤ b) :
    ∀ᵐ t ∂TensorLaw r n μ, ∀ i : TensorIndex r n, |t i| ≤ b := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : TensorIndex r n ↦ μ) i).quasiMeasurePreserving.tendsto_ae.eventually hbdd

/-- Theorem 1, probability bound. For b > 0 use Theorem 2 at the law
of an entry divided by b and pull its event back to the original tensor. -/
theorem bounded_injectiveNorm_tail_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hR : 0 < R) (hμ : SymmetricLaw μ) {b : ℝ} (hb : 0 ≤ b) (hbdd : ∀ᵐ z ∂μ, |z| ≤ b)
    (hr : 0 < r) (hn : ∀ j, 2 ≤ n j) :
    let N := (univ : Finset (Fin r)).sup n
    (TensorLaw r n μ).real {t |
      tailConstant r R * (b + Real.sqrt ((N : ℝ) * ∫ z, z ^ 2 ∂μ) + (⨆ j, FiberMaximum t j)) <
        InjectiveNorm t} ≤ (N : ℝ) ^ (-R) := by
  classical
  dsimp only
  let N := (univ : Finset (Fin r)).sup n
  let L := Nat.clog 4 N + 1
  let P := TensorLaw r n μ
  have : IsProbabilityMeasure P := by unfold P TensorLaw; infer_instance
  have hn0 (j : Fin r) : 0 < n j := (by norm_num : 0 < 2).trans_le (hn j)
  have hnN (j : Fin r) : n j ≤ N := le_sup (mem_univ j)
  have hC := tailConstant_pos r hR
  rcases hb.eq_or_lt with hb0 | hbpos
  · subst b
    refine (ENNReal.toReal_mono (measure_ne_top P ∅) (measure_mono_ae ?_)).trans ?_
    · filter_upwards [ae_tensor_entries_bounded (n := n) hbdd] with t ht ht'
      have hz (i : TensorIndex r n) : |t i| = 0 := le_antisymm (ht i) (abs_nonneg _)
      have hzero := injectiveNorm_le_sum_abs hn0 t
      simp only [hz, sum_const_zero] at hzero
      have hφ := iSup_fiberMaximum_nonneg hr hn0 t
      exact ((not_lt_of_ge (hzero.trans (by positivity))) ht').elim
    · rw [measure_empty, ENNReal.toReal_zero]
      positivity
  let ν := μ.map (fun z ↦ z / b)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  have hsym : SymmetricLaw ν := by
    unfold SymmetricLaw ν
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have heq : Neg.neg ∘ (fun z : ℝ ↦ z / b) = (fun z : ℝ ↦ z / b) ∘ Neg.neg := by
      funext z
      simp [neg_div]
    rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), hμ]
  have hunit : ∀ᵐ z ∂ν, |z| ≤ 1 := by
    unfold ν
    rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
    filter_upwards [hbdd] with z hz
    rwa [abs_div, abs_of_pos hbpos, div_le_iff₀ hbpos, one_mul]
  let σ2 := ∫ z : ℝ, z ^ 2 ∂ν
  have hσ : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hσ1 : σ2 ≤ 1 := by
    have hsq : ∀ᵐ z ∂ν, z ^ 2 ≤ 1 := hunit.mono fun z hz ↦ by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg z) hz 2
    simpa using integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z : ℝ ↦ sq_nonneg z) (integrable_const (1 : ℝ)) hsq
  have hscale : Real.sqrt ((N : ℝ) * σ2) = Real.sqrt ((N : ℝ) * ∫ z, z ^ 2 ∂μ) / b := by
    unfold σ2 ν
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [div_pow]
    rw [integral_div, ← mul_div_assoc, Real.sqrt_div
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)), Real.sqrt_sq hbpos.le]
  let E := Simultaneous n L N R σ2
  have hE : MeasurableSet E := measurableSet_simultaneous _
  have hgood : 1 - (N : ℝ)^(-R) < (TensorLaw r n ν).real E :=
    simultaneous_group_bound hR hsym hunit hr hn
  have hpres := normalize_preserving n b μ
  let B := normalizeTensor b ⁻¹' Eᶜ
  have hprob : P.real B ≤ (N : ℝ)^(-R) := by
    change (TensorLaw r n μ).real (normalizeTensor b ⁻¹' Eᶜ) ≤ _
    rw [hpres.measureReal_preimage hE.compl.nullMeasurableSet]
    have : IsProbabilityMeasure (TensorLaw r n ν) := by unfold TensorLaw; infer_instance
    rw [probReal_compl_eq_one_sub hE]
    linarith
  refine (ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae ?_)).trans hprob
  filter_upwards [ae_tensor_entries_bounded (n := n) hbdd] with t ht ht'
  intro h
  have hu (i : TensorIndex r n) : |normalizeTensor b t i| ≤ 1 := by
    rw [normalizeTensor, abs_div, abs_of_pos hbpos, div_le_iff₀ hbpos, one_mul]
    exact ht i
  have hle := unit_injectiveNorm_le hσ hσ1 hR hr hn0 hnN h hu
  rw [hscale] at hle
  exact (not_lt_of_ge (restore_scale hbpos hC.le hr hn0 t hle)) ht'

end NLA.Statements.TR21

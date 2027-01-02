import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic

/-! Exponential bounds for a sum of clipped, independent symmetric entries. -/

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace NLA.Statements.TR21

/-- The scalar law is invariant under reflection about zero. -/
def SymmetricLaw (μ : Measure ℝ) : Prop := μ.map Neg.neg = μ

/-- Retain a scalar precisely when its magnitude is at most the cutoff. -/
noncomputable def clipAt (u z : ℝ) : ℝ := if |z| ≤ u then z else 0

theorem measurable_clipAt (u : ℝ) : Measurable (clipAt u) := by
  exact measurable_id.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const

@[simp] theorem clipAt_neg (u z : ℝ) : clipAt u (-z) = -clipAt u z := by
  by_cases h : |z| ≤ u <;> simp [clipAt, h]

theorem abs_clipAt_le {u : ℝ} (hu : 0 ≤ u) (z : ℝ) : |clipAt u z| ≤ u := by
  unfold clipAt
  split <;> simp_all

theorem clipAt_sq_le (u z : ℝ) : (clipAt u z) ^ 2 ≤ z ^ 2 := by
  unfold clipAt
  split <;> simp [sq_nonneg]

theorem cosh_sub_one_le_mul_sq {x m : ℝ} (hm : 0 < m) (hx : |x| ≤ m) :
    Real.cosh x - 1 ≤ ((Real.cosh m - 1) / m ^ 2) * x ^ 2 := by
  let f (z : ℝ) (k : ℕ) := z ^ (2 * k) / ((2 * k).factorial : ℝ)
  have hsum (z : ℝ) : Summable (fun k ↦ f z (k + 1)) :=
    (summable_nat_add_iff 1).2 (Real.hasSum_cosh z).summable
  have hrepr (z : ℝ) : Real.cosh z - 1 = ∑' k, f z (k + 1) := by
    rw [Real.cosh_eq_tsum, (Real.hasSum_cosh z).summable.tsum_eq_zero_add]
    simp [f]
  rw [hrepr x, hrepr m, div_mul_eq_mul_div, div_eq_mul_inv]
  rw [mul_assoc, ← tsum_mul_right]
  apply (hsum x).tsum_le_tsum _ ((hsum m).mul_right (x ^ 2 * (m ^ 2)⁻¹))
  intro k
  have hk : x ^ (2 * k) ≤ m ^ (2 * k) := by
    have h := pow_le_pow_left₀ (pow_nonneg (abs_nonneg x) 2)
      (pow_le_pow_left₀ (abs_nonneg x) hx 2) k
    simpa only [← pow_mul, sq_abs] using h
  simp only [f, Nat.mul_succ, pow_add]
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm.ne'
  calc
    _ ≤ (m ^ (2 * k) * x ^ 2) / ((2 * k + 2).factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp

private theorem integral_exp_clip_eq_cosh {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : SymmetricLaw μ) {u : ℝ} (hu : 0 ≤ u) (a lam : ℝ) :
    (∫ z, Real.exp (lam * clipAt u (a * z)) ∂μ) =
      ∫ z, Real.cosh (lam * clipAt u (a * z)) ∂μ := by
  let f := fun z : ℝ ↦ clipAt u (a * z)
  have hf : Measurable f := (measurable_clipAt u).comp (by fun_prop)
  have hneg (z : ℝ) : f (-z) = -f z := by simp [f, mul_neg]
  have hint (t : ℝ) : Integrable (fun z ↦ Real.exp (t * f z)) μ :=
    integrable_exp_mul_of_mem_Icc hf.aemeasurable
      (Filter.Eventually.of_forall fun z ↦ abs_le.mp (abs_clipAt_le hu (a * z)))
  have hs : (∫ z, Real.exp (lam * f z) ∂μ) = ∫ z, Real.exp ((-lam) * f z) ∂μ := by
    calc
      _ = ∫ z, Real.exp (lam * f z) ∂μ.map Neg.neg := by rw [hμ]
      _ = _ := by
        rw [integral_map (by fun_prop)]
        · simp_rw [hneg, mul_neg, neg_mul]
        · exact (Real.measurable_exp.comp (hf.const_mul lam)).aestronglyMeasurable
  simp_rw [Real.cosh_eq, ← neg_mul]
  rw [integral_div, integral_add (hint lam) (hint (-lam)), ← hs]
  ring

private theorem scalar_mgf_clip_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : SymmetricLaw μ) {u m : ℝ} (hu : 0 < u) (hm : 0 < m)
    (a : ℝ) (hsecond : Integrable (fun z : ℝ ↦ z ^ 2) μ) :
    (∫ z, Real.exp ((m / u) * clipAt u (a * z)) ∂μ) ≤
      Real.exp (((Real.cosh m - 1) / u ^ 2) * (a ^ 2 * ∫ z, z ^ 2 ∂μ)) := by
  rw [integral_exp_clip_eq_cosh hμ hu.le]
  let C := (Real.cosh m - 1) / u ^ 2
  have hC : 0 ≤ C := div_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (sq_nonneg _)
  let f := fun z : ℝ ↦ clipAt u (a * z)
  have hf : Measurable f := (measurable_clipAt u).comp (by fun_prop)
  have hpt (z : ℝ) : Real.cosh (m / u * f z) ≤ 1 + C * (a ^ 2 * z ^ 2) := by
    have habs : |m / u * f z| ≤ m := by
      rw [abs_mul, abs_of_pos (div_pos hm hu)]
      exact (mul_le_mul_of_nonneg_left (abs_clipAt_le hu.le (a * z)) (by positivity)).trans_eq
        (div_mul_cancel₀ _ hu.ne')
    have hcosh := cosh_sub_one_le_mul_sq hm habs
    have heq : ((Real.cosh m - 1) / m ^ 2) * (m / u * f z) ^ 2 = C * (f z) ^ 2 := by
      dsimp [C]
      field_simp
    rw [heq] at hcosh
    have hsq : (f z) ^ 2 ≤ a ^ 2 * z ^ 2 := by simpa only [mul_pow] using clipAt_sq_le u (a * z)
    linarith [mul_le_mul_of_nonneg_left hsq hC]
  have h_exp (v : ℝ) : Integrable (fun z ↦ Real.exp (v * f z)) μ :=
    integrable_exp_mul_of_mem_Icc hf.aemeasurable
      (Filter.Eventually.of_forall fun z ↦ abs_le.mp (abs_clipAt_le hu.le (a * z)))
  have hl : Integrable (fun z ↦ Real.cosh (m / u * f z)) μ := by
    simp_rw [Real.cosh_eq, ← neg_mul]
    exact ((h_exp _).add (h_exp _)).div_const _
  have hr := (integrable_const (1 : ℝ)).add ((hsecond.const_mul (a ^ 2)).const_mul C)
  -- Apply log x ≤ x - 1 to the cosh expectation before exponentiating.
  let M := ∫ z, Real.cosh (m / u * f z) ∂μ
  have hM : 0 < M := by
    have h1 : 1 ≤ M := by
      simpa using integral_mono (integrable_const (1 : ℝ)) hl (fun _ ↦ Real.one_le_cosh _)
    exact zero_lt_one.trans_le h1
  have hlog : Real.log M ≤ C * (a ^ 2 * ∫ z, z ^ 2 ∂μ) := by
    refine (Real.log_le_sub_one_of_pos hM).trans ?_
    have h : M ≤ ∫ z, 1 + C * (a ^ 2 * z ^ 2) ∂μ := integral_mono hl hr hpt
    rw [integral_add (integrable_const _) ((hsecond.const_mul (a ^ 2)).const_mul C)] at h
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at h
    linarith
  exact (Real.exp_log hM).symm.trans_le (Real.exp_le_exp.mpr hlog)

/-- A two-sided exponential tail for a single group, with the same quadratic
moment and cutoff dependence as in the direct proof. -/
theorem measure_abs_sum_clipAt_ge_le {ι : Type*} [Fintype ι]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : SymmetricLaw μ)
    {u m : ℝ} (hu : 0 < u) (hm : 0 < m) (a : ι → ℝ) (v : ℝ)
    (hsecond : Integrable (fun z : ℝ ↦ z ^ 2) μ) :
    (Measure.pi (fun _ : ι ↦ μ)).real
      {z | ((Real.cosh m - 1) / (m * u)) * (∑ i, a i ^ 2 * ∫ y, y ^ 2 ∂μ) +
          (u / m) * v ≤ |∑ i, clipAt u (a i * z i)|} ≤ 2 * Real.exp (-v) := by
  classical
  let P := Measure.pi (fun _ : ι ↦ μ)
  let X (z : ι → ℝ) := ∑ i, clipAt u (a i * z i)
  let V := ∑ i, a i ^ 2 * ∫ y, y ^ 2 ∂μ
  let A := ((Real.cosh m - 1) / (m * u)) * V + (u / m) * v
  let C := (Real.cosh m - 1) / u ^ 2
  let lam := m / u
  have hX : Measurable X := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_clipAt u).comp (by fun_prop)
  have hXb (z : ι → ℝ) : |X z| ≤ (Fintype.card ι : ℝ) * u := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ ↦ abs_clipAt_le hu.le (a i * z i))
  have hint (t : ℝ) : Integrable (fun z ↦ Real.exp (t * X z)) P :=
    integrable_exp_mul_of_mem_Icc hX.aemeasurable (Filter.Eventually.of_forall fun z ↦ abs_le.mp (hXb z))
  have hmgf (e : ℝ) (he : e ^ 2 = 1) : mgf X P (e * lam) ≤ Real.exp (C * V) := by
    have he' : e = 1 ∨ e = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm)
    have hcomm (i : ι) (z : ℝ) : e * lam * clipAt u (a i * z) = lam * clipAt u ((e * a i) * z) := by
      obtain rfl | rfl := he' <;> simp [neg_mul, mul_comm]
    unfold mgf X P
    simp_rw [mul_sum, hcomm, Real.exp_sum]
    rw [integral_fintype_prod_eq_prod
      (E := fun _ : ι ↦ ℝ) (fun i z ↦ Real.exp (lam * clipAt u ((e * a i) * z)))]
    have hprod := prod_le_prod
      (f := fun i ↦ ∫ z, Real.exp (lam * clipAt u ((e * a i) * z)) ∂μ)
      (g := fun i ↦ Real.exp (C * ((e * a i) ^ 2 * ∫ y, y ^ 2 ∂μ)))
      (s := univ)
      (fun i _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (fun i _ ↦ scalar_mgf_clip_le hμ hu hm (e * a i) hsecond)
    simpa only [mul_pow, he, one_mul, ← Real.exp_sum, ← mul_sum] using hprod
  have hup := measure_ge_le_exp_mul_mgf (X := X) A (div_nonneg hm.le hu.le) (hint lam)
  have hdown := measure_le_le_exp_mul_mgf (X := X) (-A) (neg_nonpos.mpr (div_nonneg hm.le hu.le)) (hint (-lam))
  have hp : -lam * A + C * V = -v := by
    dsimp [lam, A, C]
    field_simp
    ring
  have hs : {z | A ≤ |X z|} = {z | A ≤ X z} ∪ {z | X z ≤ -A} := by
    ext z
    simp [abs_eq_max_neg, le_neg]
  change P.real {z | A ≤ |X z|} ≤ _
  rw [hs]
  refine (measureReal_union_le _ _).trans ?_
  have h₁ : P.real {z | A ≤ X z} ≤ Real.exp (-v) := by
    have hmgf₁ : mgf X P lam ≤ Real.exp (C * V) := by simpa using hmgf 1 (by norm_num)
    calc
      _ ≤ Real.exp (-lam * A) * mgf X P lam := hup
      _ ≤ Real.exp (-lam * A) * Real.exp (C * V) :=
        mul_le_mul_of_nonneg_left hmgf₁ (Real.exp_nonneg _)
      _ = Real.exp (-v) := by rw [← Real.exp_add, hp]
  have h₂ : P.real {z | X z ≤ -A} ≤ Real.exp (-v) := by
    have hmgf₂ : mgf X P (-lam) ≤ Real.exp (C * V) := by simpa using hmgf (-1) (by norm_num)
    calc
      _ ≤ Real.exp (-(-lam) * (-A)) * mgf X P (-lam) := hdown
      _ ≤ Real.exp (-lam * A) * Real.exp (C * V) := by
        rw [neg_neg, mul_neg, ← neg_mul]
        exact mul_le_mul_of_nonneg_left hmgf₂ (Real.exp_nonneg _)
      _ = Real.exp (-v) := by rw [← Real.exp_add, hp]
  linarith

/-- Lemma 4 with a general variance coefficient. In the dyadic application
u = 4⁻ᵏ, m = L + 1 − k and variancePenalty_le permits the choice A = 64N. -/
theorem measure_group_tail_le {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : SymmetricLaw μ) {u m A : ℝ} (hu : 0 < u) (hm : 0 < m)
    (hA : (Real.cosh m - 1) / (m * u) ≤ A)
    (a : ι → ℝ) (v : ℝ) (hsecond : Integrable (fun z : ℝ ↦ z ^ 2) μ) :
    (Measure.pi (fun _ : ι ↦ μ)).real
      {z | A * (∑ i, a i ^ 2 * ∫ y, y ^ 2 ∂μ) + (u / m) * v <
        |∑ i, clipAt u (a i * z i)|} ≤ 2 * Real.exp (-v) := by
  refine le_trans ?_ (measure_abs_sum_clipAt_ge_le hμ hu hm a v hsecond)
  refine measureReal_mono ?_
  intro z hz
  have hV : 0 ≤ ∑ i, a i ^ 2 * ∫ y, y ^ 2 ∂μ :=
    sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hA hV) _).trans (le_of_lt hz)

end NLA.Statements.TR21

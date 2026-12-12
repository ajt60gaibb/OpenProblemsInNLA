import Lee.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Continuity in the exponent, using the interpolation theorem for the unrestricted optimum. -/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20 Set

/-- Continuity of each fixed Schatten norm as the exponent varies. -/
theorem continuousOn_exponent_Icc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ContinuousOn (fun p => schattenNorm p A) (Icc 1 2) := by
  have hp (p : ℝ) (h : p ∈ Icc (1 : ℝ) 2) : 0 < p := zero_lt_one.trans_le h.1
  have hs : ContinuousOn (fun p : ℝ => ∑ i : Fin n, singularValue A i ^ p) (Icc 1 2) :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.rpow continuousOn_id (fun p h => Or.inr (hp p h))
  have hi : ContinuousOn (fun p : ℝ => 1 / p) (Icc 1 2) :=
    continuousOn_const.div continuousOn_id fun p h => (hp p h).ne'
  exact hs.rpow hi (fun p h => Or.inr (one_div_pos.mpr (hp p h)))

/-- Zero denominators are independent of the positive exponent. -/
theorem schattenNorm_zero_transfer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {p q : ℝ} (h : schattenNorm p A = 0) (hq : 0 < q) :
    schattenNorm q A = 0 := by
  have hσ (i : Fin n) : 0 ≤ singularValue A i := Real.sqrt_nonneg _
  have hn : ∀ i ∈ Finset.univ, 0 ≤ singularValue A i ^ p := fun i _ =>
    Real.rpow_nonneg (hσ i) p
  have ht := ((Real.rpow_eq_zero_iff_of_nonneg (Finset.sum_nonneg hn)).mp h).1
  have hz (i : Fin n) : singularValue A i = 0 :=
    ((Real.rpow_eq_zero_iff_of_nonneg (hσ i)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg hn).mp ht i (Finset.mem_univ _))).1
  simp [schattenNorm, hz, Real.zero_rpow hq.ne', Real.zero_rpow (inv_pos.mpr hq).ne']

/-- The Lee ratio of a fixed tuple is continuous in the exponent. -/
theorem continuousOn_ratio_Icc {m n : ℕ} (A : Tuple m n) :
    ContinuousOn (fun p => ratio p A) (Icc 1 2) := by
  by_cases hd : ∀ p ∈ Icc (1 : ℝ) 2, den p A ≠ 0
  · exact (continuousOn_exponent_Icc _).div (continuousOn_exponent_Icc _) hd
  push Not at hd
  obtain ⟨p, _, hz⟩ := hd
  apply (continuousOn_const (c := (0 : ℝ))).congr
  intro q hq
  have eq : den q A = 0 := schattenNorm_zero_transfer _ hz (zero_lt_one.trans_le hq.1)
  simp [ratio, eq]

theorem continuousOn_exponent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ContinuousOn (fun p => schattenNorm p A) (Ioo 1 2) :=
  (continuousOn_exponent_Icc A).mono Ioo_subset_Icc_self

theorem continuousOn_ratio {m n : ℕ} (A : Tuple m n) :
    ContinuousOn (fun p => ratio p A) (Ioo 1 2) :=
  (continuousOn_ratio_Icc A).mono Ioo_subset_Icc_self

private theorem inv_mem_half {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) 2) :
    p⁻¹ ∈ Ioo (2 : ℝ)⁻¹ 1 := by
  have h : 0 < p := zero_lt_one.trans hp.1
  exact ⟨(inv_lt_inv₀ (by norm_num) h).mpr hp.2, (inv_lt_one₀ h).mpr hp.1⟩

private theorem inv_mem_one {x : ℝ} (hx : x ∈ Ioo (2 : ℝ)⁻¹ 1) :
    x⁻¹ ∈ Ioo (1 : ℝ) 2 := by
  have h : 0 < x := lt_trans (by norm_num) hx.1
  exact ⟨(one_lt_inv₀ h).mpr hx.2, by
    simpa using (inv_lt_inv₀ h (by norm_num)).mpr hx.1⟩

private theorem continuousOn_of_hadamard (f : ℝ → ℝ)
    (hf : ∀ p ∈ Ioo (1 : ℝ) 2, 0 ≤ f p)
    (hint : ∀ {p₀ p p₁ t : ℝ}, 1 < p₀ → p₀ < p → p < p₁ → p₁ < 2 →
      0 < t → t < 1 → 1 / p = (1-t) / p₀ + t / p₁ →
      f p ≤ f p₀ ^ (1-t) * f p₁ ^ t) :
    ContinuousOn f (Ioo 1 2) := by
  have step {x y a b : ℝ} (hx : x ∈ Ioo (2:ℝ)⁻¹ 1) (hy : y ∈ Ioo (2:ℝ)⁻¹ 1)
      (hxy : y < x) (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
      f (a*x + b*y)⁻¹ ≤ a * f x⁻¹ + b * f y⁻¹ := by
    have hxp : 0 < x := lt_trans (by norm_num) hx.1
    have hyp : 0 < y := lt_trans (by norm_num) hy.1
    have hw : 0 < a*x + b*y := by positivity
    have hleft : x⁻¹ < (a*x+b*y)⁻¹ := (inv_lt_inv₀ hxp hw).mpr
      (by nlinarith [mul_lt_mul_of_pos_left hxy hb])
    have hright : (a*x+b*y)⁻¹ < y⁻¹ := (inv_lt_inv₀ hw hyp).mpr
      (by nlinarith [mul_lt_mul_of_pos_left hxy ha])
    have hp := inv_mem_one hx
    have hq := inv_mem_one hy
    refine le_trans ?_ (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hf _ hp) (hf _ hq) hab)
    have h := hint hp.1 hleft hright hq.2 hb (by linarith) (by
      rw [show 1-b=a by linarith]
      simp only [div_inv_eq_mul, one_mul])
    rwa [show 1-b=a by linarith] at h
  have hc : ConvexOn ℝ (Ioo (2 : ℝ)⁻¹ 1) (fun x => f x⁻¹) := by
    refine convexOn_iff_pairwise_pos.mpr ⟨convex_Ioo _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rcases lt_or_gt_of_ne hxy with h|h
    · rw [add_comm (a*x) _, add_comm (a*f x⁻¹) _]
      exact step hy hx h hb ha (by linarith)
    exact step hx hy h ha hb hab
  have hi : ContinuousOn (fun p : ℝ => p⁻¹) (Ioo 1 2) :=
    continuousOn_id.inv₀ (fun _ hp => (zero_lt_one.trans hp.1).ne')
  simpa [Function.comp_def] using (hc.continuousOn isOpen_Ioo).comp hi
    (show MapsTo (fun p : ℝ => p⁻¹) (Ioo 1 2) (Ioo (2 : ℝ)⁻¹ 1) from fun _ hp => inv_mem_half hp)
/-- Log-convex interpolation in reciprocal exponent for the all-order constant. -/
theorem sharp_hadamard {m : ℕ} (hm : 1 ≤ m) {p₀ p p₁ t : ℝ} (h₀ : 1 < p₀)
    (h₀p : p₀ < p) (hp₁ : p < p₁) (h₁ : p₁ < 2) (ht : 0 < t) (ht' : t < 1)
    (hint : 1 / p = (1-t) / p₀ + t / p₁) :
    sharp m p ≤ sharp m p₀ ^ (1-t) * sharp m p₁ ^ t := by
  have h₀' := h₀p.trans (hp₁.trans h₁)
  have h₁' := h₀.trans (h₀p.trans hp₁)
  have hl := sharp_nonneg hm h₀ h₀'
  have hu := sharp_nonneg hm h₁' h₁
  apply sharp_le (by positivity)
  intro n A
  exact schattenNorm_hadamard_three_lines h₀.le h₀p hp₁ ht ht' hint hl hu
    (fun B => sharp_bound hm h₀ h₀' B) (fun B => sharp_bound hm h₁' h₁ B) A

/-- Continuity of the unrestricted optimum for interior exponents. -/
theorem continuousOn_sharp {m : ℕ} (hm : 1 ≤ m) : ContinuousOn (sharp m) (Ioo 1 2) :=
  continuousOn_of_hadamard _ (fun _ hp => sharp_nonneg hm hp.1 hp.2) (sharp_hadamard hm)

end Lee

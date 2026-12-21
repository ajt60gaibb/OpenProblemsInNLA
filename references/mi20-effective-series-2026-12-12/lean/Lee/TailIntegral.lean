import Lee.TailDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
Comparison of spectral moments with independently normalized matrix orders.
The horizontal displacement is charged per eigenvalue and the vertical
displacement is integrated over the common bounded spectral range.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Block Matrix MeasureTheory Set intervalIntegral

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def below (x t : ℝ) : ℝ := if t < x then 1 else 0

private theorem below_int (x R : ℝ) : IntervalIntegrable (below x) volume 0 R := by
  apply Antitone.intervalIntegrable
  intro u v huv
  by_cases hv : v < x
  · simp [below, hv, huv.trans_lt hv]
  · simp only [below, ite_eq_right hv]
    split <;> norm_num

private theorem below_integral {x R : ℝ} (hx : 0 ≤ x) (hR : x ≤ R) :
    (∫ t in (0:ℝ)..R, below x t) = x := by
  have he : (∫ t in (0:ℝ)..R, below x t) =
      ∫ t in (0:ℝ)..R, {u : ℝ | u ≤ x}.indicator (fun _ => (1:ℝ)) t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne x] with t ht _
    simp [below, Set.indicator, le_iff_lt_or_eq, ht]
  rw [he, intervalIntegral.integral_indicator (show x ∈ Icc 0 R from ⟨hx,hR⟩),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

private theorem counts_int (a : ι → ℝ) (R : ℝ) :
    IntervalIntegrable (fun t => ∑ i, below (a i) t) volume 0 R := by
  have h : (fun t => ∑ i, below (a i) t) = ∑ i, below (a i) := by
    funext t
    rw [Finset.sum_apply]
  rw [h]
  exact IntervalIntegrable.sum _ (fun i _ => below_int _ _)

private theorem counts_integral (a : ι → ℝ) {R : ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ R) :
    (∫ t in (0:ℝ)..R, ∑ i, below (a i) t) = ∑ i, a i := by
  rw [intervalIntegral.integral_finsetSum (f := fun i => below (a i))
    (fun i _ => below_int _ _)]
  exact Finset.sum_congr rfl fun i _ => below_integral (ha i).1 (ha i).2

private theorem counts_comparison (a : ι → ℝ) (b : κ → ℝ) {R n k θ : ℝ}
    (hR : 0 ≤ R) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ R) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ R)
    (h : ∀ t : ℝ, 0 ≤ t → (∑ i, below (a i) t) / n ≤ (∑ i, below (b i) t) / k + θ) :
    (∑ i, a i) / n ≤ (∑ i, b i) / k + R * θ := by
  have hic := (intervalIntegrable_const (a:=(0:ℝ)) (b:=R) (μ:=volume) (c:=θ))
  have hi := intervalIntegral.integral_mono_on hR ((counts_int a R).div_const n)
    (((counts_int b R).div_const k).add hic) (fun t ht => h t ht.1)
  rw [intervalIntegral.integral_add ((counts_int b R).div_const k) hic,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_div, counts_integral a ha, counts_integral b hb] at hi
  exact hi

private theorem below_rpow {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (x : ℝ) :
    below ((max x 0)^p) t = if t ^ p⁻¹ < x then 1 else 0 := by
  have ht' := Real.rpow_nonneg ht p⁻¹
  have h : t < (max x 0)^p ↔ t ^ p⁻¹ < x := by
    have hh := Real.rpow_lt_rpow_iff ht' (le_max_right x 0) hp
    rw [Real.rpow_inv_rpow ht hp.ne', lt_max_iff, or_iff_left (not_lt.mpr ht')] at hh
    exact hh
  simp only [below, h]

private theorem tangent_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 < p) :
    x^p ≤ y^p + p * x^(p-1) * (x-y) := by
  have hp0 := zero_lt_one.trans hp
  rcases hx.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow hp0.ne', Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero,
      zero_mul, add_zero]
    exact Real.rpow_nonneg hy _
  have hs : -1 ≤ y / x - 1 := by linarith [div_nonneg hy h.le]
  have hb := mul_le_mul_of_nonneg_right (one_add_mul_self_le_rpow_one_add hs hp.le)
    (Real.rpow_nonneg h.le p)
  rw [show 1 + (y / x - 1) = y / x by ring, ← Real.mul_rpow (div_nonneg hy h.le) h.le,
    div_mul_cancel₀ _ h.ne'] at hb
  rw [Real.rpow_sub_one h.ne']
  field_simp at hb ⊢
  linarith


private theorem shift_cost {d θ p x : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ)
    (hp : 1 < p) (hp' : p < 2) (hx : x ≤ 8*d) :
    (max x 0)^p ≤ (max (x-θ*d) 0)^p + 16 * θ * d^p := by
  have hp1 := sub_pos.mpr hp
  have hδ := mul_nonneg hθ hd.le
  have hmax : max x 0 - max (x-θ*d) 0 ≤ θ*d := by
    exact sub_le_iff_le_add'.mpr (max_le
      (by linarith [le_max_left (x-θ*d) 0])
      (add_nonneg (le_max_right _ _) hδ))
  have hpow : (max x 0)^(p-1) ≤ 8 * d^(p-1) := by
    have h8 : (8:ℝ)^(p-1) ≤ 8 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 8 by norm_num)
        (show p-1 ≤ 1 by linarith)
    calc
      _ ≤ (8*d)^(p-1) := Real.rpow_le_rpow (le_max_right _ _)
        (max_le hx (by positivity)) hp1.le
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hd.le]
        exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hd.le _)
  apply (tangent_rpow (le_max_right x 0) (le_max_right (x-θ*d) 0) hp).trans
  apply add_le_add_right
  calc
    _ ≤ p*(max x 0)^(p-1)*(θ*d) :=
      mul_le_mul_of_nonneg_left hmax (mul_nonneg (zero_lt_one.trans hp).le
        (Real.rpow_nonneg (le_max_right _ _) _))
    _ ≤ 2*(8 * d^(p-1))*(θ*d) := mul_le_mul_of_nonneg_right
      (mul_le_mul hp'.le hpow (Real.rpow_nonneg (le_max_right _ _) _) (by norm_num)) hδ
    _ = _ := by rw [Real.rpow_sub_one hd.ne']; field_simp; ring

private theorem shift_sum {d θ p n : ℝ} (a : ι → ℝ)
    (hd : 0 < d) (hθ : 0 ≤ θ) (hp : 1 < p) (hp' : p < 2) (hn : 0 < n)
    (hc : (Fintype.card ι : ℝ) ≤ 2*n) (hx : ∀ i, a i ≤ 8*d) :
    (∑ i, (max (a i) 0)^p) / n ≤ (∑ i, (max (a i-θ*d) 0)^p) / n + 32 * θ * d^p := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => shift_cost hd hθ hp hp' (hx i))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right h hn.le).trans
  rw [add_div]
  apply add_le_add_right
  rw [div_le_iff₀ hn]
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ 16 * θ * d^p by positivity)).trans_eq (by ring)

variable [DecidableEq ι] [DecidableEq κ]

private theorem eval_le_of_vanishing {A : Matrix ι ι ℂ} (ha : A.IsHermitian) {R : ℝ}
    (hA : tail A R = 0) (i : ι) : ha.eigenvalues i ≤ R := by
  rw [tail, spectralSum_eq _ ha] at hA
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun j => if R < ha.eigenvalues j then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (Finset.mem_univ i)
  by_contra! hi
  rw [hA, ite_eq_left hi] at h
  norm_num at h

/-- A one-sided comparison of normalized spectral tails gives a one-sided
comparison of the positive moments. The normalizer may be half the matrix
order, as in the Hermitian block linearization. -/
theorem posTrace_le_of_tail {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) {d θ p n k : ℝ}
    (hd : 0 < d) (hθ : 0 ≤ θ) (hp : 1 < p) (hp' : p < 2) (hn : 0 < n) (_hk : 0 < k)
    (hc : (Fintype.card ι : ℝ) ≤ 2*n) (hA : tail A (8*d) = 0) (hB : tail B (8*d) = 0)
    (h : ∀ t : ℝ, 0 ≤ t → tail A (t+θ*d) / n ≤ tail B t / k + θ) :
    posTrace p A / n ≤ posTrace p B / k + 100 * θ * d^p := by
  have hp0 := zero_lt_one.trans hp
  have hR : 0 ≤ (8*d)^p := by positivity
  have ht := eval_le_of_vanishing ha hA
  have hu := eval_le_of_vanishing hb hB
  have hr {x : ℝ} (hx : x ≤ 8*d) : 0 ≤ (max x 0)^p ∧ (max x 0)^p ≤ (8*d)^p :=
    ⟨Real.rpow_nonneg (le_max_right _ _) _, Real.rpow_le_rpow (le_max_right _ _)
      (max_le hx (by positivity)) hp0.le⟩
  have hs (i : ι) : ha.eigenvalues i - θ*d ≤ 8*d :=
    (sub_le_self _ (mul_nonneg hθ hd.le)).trans (ht i)
  have hc' := counts_comparison
    (fun i => (max (ha.eigenvalues i - θ*d) 0)^p) (fun i => (max (hb.eigenvalues i) 0)^p)
    (n:=n) (k:=k) (θ:=θ) hR (fun i => hr (hs i)) (fun i => hr (hu i))
    (by
      intro t ht'
      have hi := h (t ^ p⁻¹) (Real.rpow_nonneg ht' _)
      rw [tail, tail, spectralSum_eq _ ha, spectralSum_eq _ hb] at hi
      simp only [below_rpow ht' hp0, lt_sub_iff_add_lt]
      exact hi)
  have h8 : (8*d)^p * θ ≤ 64 * θ * d^p := by
    have h8p : (8:ℝ)^p ≤ 64 := by
      have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 8 by norm_num) hp'.le
      norm_num [Real.rpow_two] at hh
      exact hh
    rw [Real.mul_rpow (by norm_num) hd.le]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8p
      (Real.rpow_nonneg hd.le _)) hθ).trans_eq (by ring)
  rw [posTrace, posTrace, spectralSum_eq _ ha, spectralSum_eq _ hb]
  have hδ := shift_sum _ hd hθ hp hp' hn hc ht
  linarith [mul_nonneg hθ (Real.rpow_nonneg hd.le p)]

end Lee.Cert

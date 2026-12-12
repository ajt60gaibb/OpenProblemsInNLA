import Lee.BandMask
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases

/-!
Applying the overlapping windows to dyadic spectral levels. Zero levels
are assigned labels without cost since compression discards the kernel.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Cert
namespace Window
open Real

/-- Exponential decay absorbs the fourth power of the level separation. -/
lemma fourth_decay (n : ℕ) : (n:ℝ)^4 ≤ 512 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n < 6
    · interval_cases n <;> norm_num
    have hl : (6:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
    have h₁ : (n:ℝ) + 1 ≤ 7/6 * n := by linarith
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 4
    rw [mul_pow] at h₂
    rw [Nat.cast_succ, pow_succ (2:ℝ)]
    linarith [show (0:ℝ) ≤ 2^n by positivity]

lemma level_gap {j k : ℤ} {x y : ℝ} (hx : (2:ℝ)^j ≤ x)
    (hy : y < (2:ℝ)^(k+1)) (h : y ≤ x) (h' : (2:ℝ)^k ≤ y)
    (hx' : x < (2:ℝ)^(j+1)) :
    ((j:ℝ) - k)^4 * y ≤ 1024 * x := by
  have hkj : k ≤ j := by
    by_contra! hkj
    have hb : (2:ℝ)^(j+1) ≤ (2:ℝ)^k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  let n := (j-k).toNat
  have hn : (n:ℤ) = j-k := by unfold n; omega
  have hn' : (n:ℝ) = (j:ℝ)-k := by exact_mod_cast hn
  have hy₀ : 0 ≤ y := le_trans (by positivity) h'
  have hb : 2^n * y ≤ 2 * x := by
    refine le_trans (mul_le_mul_of_nonneg_left hy.le (by positivity : (0:ℝ) ≤ 2^n)) ?_
    have he : (n:ℤ) + (k+1) = 1 + j := by omega
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), he,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  rw [← hn']
  linarith [mul_le_mul_of_nonneg_right (fourth_decay n) hy₀]

lemma correlation {j k : ℤ} {x y z : ℝ} {h : ℕ}
    (hx : (2:ℝ)^j ≤ x ∧ x < (2:ℝ)^(j+1))
    (hy : (2:ℝ)^k ≤ y ∧ y < (2:ℝ)^(k+1)) (hxy : y ≤ x)
    (hz : |z| ≤ 10*((j:ℝ)-k)^2 / (h:ℝ)^2) :
    z^2 * y ≤ (400 / (h:ℝ)^2)^2 * x := by
  have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hz'
  have hy₀ : 0 ≤ y := le_trans (by positivity) hy.1
  have hx₀ : 0 ≤ x := hy₀.trans hxy
  calc
    _ ≤ (10*((j:ℝ)-k)^2 / (h:ℝ)^2)^2 * y :=
      mul_le_mul_of_nonneg_right hz' hy₀
    _ = (100 / ((h:ℝ)^2)^2) * (((j:ℝ)-k)^4 * y) := by ring
    _ ≤ (100 / ((h:ℝ)^2)^2) * (1600 * x) := by
      exact mul_le_mul_of_nonneg_left
        (by linarith [level_gap hx.1 hy.2 hxy hy.1 hx.2]) (by positivity)
    _ = _ := by ring

lemma radius_bound {j a : ℤ} {h : ℕ} {x : ℝ}
    (hx : (2:ℝ)^j ≤ x ∧ x < (2:ℝ)^(j+1))
    (hw : a ≤ j ∧ j < a + h) :
    x ≤ (2:ℝ)^(a + h) ∧ (2:ℝ)^(a + h) ≤ 2^h * x := by
  constructor
  · exact hx.2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  · rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((zpow_le_zpow_right₀ (by norm_num) hw.1).trans hx.1) (by positivity)

lemma support_bound {h : ℕ} {x d v p : ℝ}
    (hp : 1 < p) (hp' : p < 2) (hx : 0 < x)
    (hd : 0 < d) (hu : d ≤ 2^h * x) (hv : 1 ≤ (h:ℝ)^2 * v^2) :
    d^p ≤ 2^(4*h) * (v^2 * x^p) := by
  have h₂ : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have he : ((2:ℝ)^h)^p ≤ 2^(2*h) := by
    rw [Nat.mul_comm, pow_mul]
    exact (rpow_le_rpow_of_exponent_le h₂ hp'.le).trans_eq (Real.rpow_two _)
  have hv' : (1:ℝ) ≤ 2^(2*h) * v^2 := hv.trans
    (mul_le_mul_of_nonneg_right (bandMask_sq_le h) (sq_nonneg _))
  calc
    d^p ≤ (2^h * x)^p := rpow_le_rpow hd.le hu (by linarith)
    _ = ((2:ℝ)^h)^p * x^p := Real.mul_rpow (by positivity) hx.le
    _ ≤ 2^(2*h) * x^p := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ 2^(2*h) * x^p * (2^(2*h) * v^2) :=
      le_mul_of_one_le_right (by positivity) hv'
    _ = _ := by rw [show 4*h = 2*h + 2*h by omega, pow_add]; ring

end Window

open Window

/-- Scalar masks with order budget and weighted correlation error. -/
theorem band_masks {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (h : ℕ) (hh : (1000:ℝ) ≤ h) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∃ (l : ℕ) (φ : Fin l → ι → ℝ) (d : Fin l → ℝ),
      (∀ b, ∑ i, φ i b ^ 2 = 1) ∧ (∀ i b, 0 ≤ φ i b ∧ φ i b ≤ 1) ∧
      (∀ i, 0 < d i) ∧ (∀ i b, φ i b ≠ 0 → t b ≤ d i) ∧
      (∑ i, (((Finset.univ.filter (fun b => φ i b ≠ 0 ∧ 0 < t b)).card : ℕ) : ℝ) * (d i)^p) ≤
        2^(4*h) * (∑ b, t b ^ p) ∧
      (∀ b c, 0 < t c → t c ≤ t b →
        (1 - ∑ i, φ i b * φ i c)^2 * t c ≤ (400 / (h:ℝ)^2)^2 * t b) := by
  classical
  have hex (b : ι) : ∃ j : ℤ, 0 < t b → (2:ℝ)^j ≤ t b ∧ t b < (2:ℝ)^(j+1) := by
    by_cases hpos : 0 < t b
    · obtain ⟨j,hj⟩ := exists_mem_Ico_zpow hpos (show (1:ℝ) < 2 by norm_num)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0,fun h => (hpos h).elim⟩
  choose j hj using hex
  obtain ⟨l, φ, a, hn, hv, hw, hc, hl⟩ := bandMask_strong h hh j
  let d : Fin l → ℝ := fun i => (2:ℝ)^(a i + h)
  have hd (i : Fin l) : 0 < d i := by unfold d; positivity
  refine ⟨l, φ, d, hn, ?_, hd, ?_, ?_, ?_⟩
  · intro i b
    refine ⟨hv i b, ?_⟩
    have hu := Finset.single_le_sum (s := Finset.univ) (f := fun i => φ i b ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hn] at hu
    nlinarith
  · intro i b he
    rcases (ht b).eq_or_lt with hz | hz
    · rw [← hz]; exact (hd i).le
    · exact (radius_bound (hj b hz) (hw i b he)).1
  · have hb (i : Fin l) :
        (((Finset.univ.filter (fun b => φ i b ≠ 0 ∧ 0 < t b)).card : ℕ) : ℝ) * (d i)^p ≤
          ∑ b, 2^(4*h) * (φ i b ^ 2 * t b ^ p) := by
      rw [← Finset.sum_boole, Finset.sum_mul]
      refine Finset.sum_le_sum (fun b _ => ?_)
      split_ifs with hbt
      · rw [one_mul]
        have hr := (radius_bound (hj b hbt.2) (hw i b hbt.1)).2
        exact support_bound hp hp' hbt.2 (hd i) hr (hl i b hbt.1)
      · rw [zero_mul]
        exact mul_nonneg (by positivity)
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (ht b) _))
    apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i))
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [←Finset.mul_sum, ←Finset.sum_mul, hn, one_mul]
  · intro b c hpos hle
    exact correlation (hj b (hpos.trans_le hle)) (hj c hpos) hle (hc b c)

end Lee.Cert

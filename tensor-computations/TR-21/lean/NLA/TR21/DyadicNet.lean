import NLA.TR21.Heavy
import Mathlib.Data.Nat.Log

/-! Dyadic rounding and extension from the finite net to the injective norm. -/

open scoped BigOperators
open Finset

namespace NLA.Statements.TR21

variable {r : ℕ} {n : Fin r → ℕ}

noncomputable def dyadic (k : ℕ) : ℝ := (1 / 2) ^ k

theorem dyadic_pos (k : ℕ) : 0 < dyadic k := by unfold dyadic; positivity

@[simp] theorem dyadic_zero : dyadic 0 = 1 := pow_zero _

theorem dyadic_succ (k : ℕ) : dyadic (k + 1) = dyadic k / 2 := by
  simp only [dyadic, pow_succ, div_eq_mul_inv, one_mul]

/-- One vector in the dyadic Euclidean ball net of depth `L`. -/
def DyadicVector {m : ℕ} (L : ℕ) (x : Fin m → ℝ) : Prop :=
  (∑ a, x a ^ 2) ≤ 1 ∧ ∀ a, x a = 0 ∨ ∃ k ≤ L, |x a| = dyadic k

private theorem exists_dyadic_coordinate {L : ℕ} {z : ℝ} (hz : |z| ≤ 1) :
    ∃ v : ℝ, (v = 0 ∨ ∃ k ≤ L, |v| = dyadic k) ∧
      v ^ 2 ≤ z ^ 2 ∧ (z - v) ^ 2 ≤ z ^ 2 / 4 + dyadic L ^ 2 := by
  classical
  by_cases h : ∃ k : ℕ, k ≤ L ∧ dyadic k ≤ |z|
  · let k := Nat.find h
    have hk : k ≤ L ∧ dyadic k ≤ |z| := Nat.find_spec h
    have hlt : |z| ≤ 2 * dyadic k := by
      by_cases h0 : k = 0
      · rw [h0, dyadic_zero]
        linarith
      · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hmin := Nat.find_min h (show l < k by omega)
        have hprev : |z| < dyadic l := lt_of_not_ge fun hp ↦ hmin ⟨by omega, hp⟩
        rw [hl, dyadic_succ]
        linarith
    obtain hz0 | hz0 := le_total 0 z
    · rw [abs_of_nonneg hz0] at hk hlt
      refine ⟨dyadic k, Or.inr ⟨k, hk.1, abs_of_pos (dyadic_pos k)⟩, ?_, ?_⟩
      · exact pow_le_pow_left₀ (dyadic_pos k).le hk.2 2
      · have hδ := pow_le_pow_left₀ (sub_nonneg.mpr hk.2)
          (show z - dyadic k ≤ z / 2 by linarith) 2
        nlinarith [sq_nonneg (dyadic L)]
    · rw [abs_of_nonpos hz0] at hk hlt
      refine ⟨-dyadic k, Or.inr ⟨k, hk.1, by simp [abs_of_pos (dyadic_pos k)]⟩, ?_, ?_⟩
      · simpa only [neg_sq] using pow_le_pow_left₀ (dyadic_pos k).le hk.2 2
      · have hδ := pow_le_pow_left₀ (show 0 ≤ -z - dyadic k by linarith [hk.2])
          (show -z - dyadic k ≤ -z / 2 by linarith) 2
        nlinarith [sq_nonneg (dyadic L)]
  · have hzL : |z| ≤ dyadic L := (lt_of_not_ge fun hle ↦ h ⟨L, le_rfl, hle⟩).le
    have hsq : z ^ 2 ≤ dyadic L ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hzL 2
    exact ⟨0, Or.inl rfl, by simpa using sq_nonneg z, by simp only [sub_zero]; linarith [sq_nonneg z]⟩

theorem exists_dyadic_rounding {m L : ℕ} (hL : (m : ℝ) * dyadic L ^ 2 ≤ 1 / 4)
    {x : Fin m → ℝ} (hx : ∑ a, x a ^ 2 ≤ 1) :
    ∃ y, DyadicVector L y ∧ ∑ a, (x a - y a) ^ 2 ≤ 1 / 2 := by
  classical
  have hentry (a : Fin m) : |x a| ≤ 1 := by
    have h := (single_le_sum (fun b _ ↦ sq_nonneg (x b)) (mem_univ a)).trans hx
    nlinarith [sq_abs (x a), abs_nonneg (x a)]
  choose y hy hsq herr using fun a ↦ exists_dyadic_coordinate (L := L) (hentry a)
  refine ⟨y, ⟨(sum_le_sum fun a _ ↦ hsq a).trans hx, hy⟩, ?_⟩
  calc
    _ ≤ ∑ a : Fin m, ((x a) ^ 2 / 4 + dyadic L ^ 2) := sum_le_sum fun a _ ↦ herr a
    _ = (∑ a, x a ^ 2) / 4 + (m : ℝ) * dyadic L ^ 2 := by
      simp [sum_add_distrib, sum_div]
    _ ≤ 1 / 2 := by linarith

theorem dyadic_depth (N : ℕ) :
    (N : ℝ) * dyadic (Nat.clog 4 N + 1) ^ 2 ≤ 1 / 4 := by
  have hpow : (N : ℝ) ≤ (4 : ℝ) ^ Nat.clog 4 N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 4) N
  rw [dyadic_succ, div_pow]
  have heq : dyadic (Nat.clog 4 N) ^ 2 = ((4 : ℝ) ^ Nat.clog 4 N)⁻¹ := by
    rw [dyadic, pow_right_comm, ← inv_pow]
    norm_num
  rw [heq]
  have hp : 0 < (4 : ℝ) ^ Nat.clog 4 N := by positivity
  suffices (N : ℝ) / (4 : ℝ) ^ Nat.clog 4 N ≤ 1 by
    rw [← mul_div_assoc, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by norm_num; exact this)
  exact (div_le_one hp).mpr hpow

/-- The factor per mode in Lemma 2, obtained from the rounding radius. -/
noncomputable def netFactor : ℝ := (1 - 1 / Real.sqrt 2)⁻¹

private theorem netDenominator_pos : 0 < 1 - 1 / Real.sqrt 2 := by
  have h : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact sub_pos.mpr ((div_lt_one (by positivity : 0 < Real.sqrt 2)).mpr h)

theorem netFactor_pos : 0 < netFactor := inv_pos.mpr netDenominator_pos

/-- Approximate a linear functional by rounding its maximising vector. -/
theorem exists_dyadic_linear {m L : ℕ} (hL : (m : ℝ) * dyadic L ^ 2 ≤ 1 / 4)
    (c : Fin m → ℝ) :
    ∃ y, DyadicVector L y ∧
      ∀ x : Fin m → ℝ, (∑ a, x a ^ 2) ≤ 1 →
        |∑ a, c a * x a| ≤ netFactor * |∑ a, c a * y a| := by
  let d := Real.sqrt (∑ a, c a ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = ∑ a, c a ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hCS (x : Fin m → ℝ) :
      |∑ a, c a * x a| ≤ d * Real.sqrt (∑ a, x a ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun a ↦ |c a|) (fun a ↦ |x a|)
  by_cases hz : d = 0
  · refine ⟨0, ⟨by simp, fun a ↦ Or.inl rfl⟩, fun x _ ↦ ?_⟩
    exact (hCS x).trans (by rw [hz, zero_mul]; exact mul_nonneg netFactor_pos.le (abs_nonneg _))
  let v := fun a ↦ c a / d
  have hv : ∑ a, v a ^ 2 = 1 := by
    simp only [v, div_pow, ← sum_div, ← hd2]
    exact div_self (pow_ne_zero _ hz)
  have hval : ∑ a, c a * v a = d := by
    simp only [v, ← mul_div_assoc, ← pow_two, ← sum_div, ← hd2]
    rw [pow_two, mul_div_cancel_right₀ _ hz]
  obtain ⟨y, hy, he⟩ := exists_dyadic_rounding hL hv.le
  have hδ : Real.sqrt (∑ a, (v a - y a) ^ 2) ≤ 1 / Real.sqrt 2 := by
    refine (Real.sqrt_le_sqrt he).trans_eq ?_
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hdiff := hCS (fun a ↦ v a - y a)
  simp only [mul_sub, sum_sub_distrib, hval] at hdiff
  have hnear := (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_left hδ hd))
  refine ⟨y, hy, fun x hx ↦ (hCS x).trans ?_⟩
  have hx' : Real.sqrt (∑ a, x a ^ 2) ≤ 1 := (Real.sqrt_le_sqrt hx).trans_eq Real.sqrt_one
  have hbound := mul_le_of_le_one_right hd hx'
  refine hbound.trans ?_
  rw [netFactor, inv_mul_eq_div]
  apply (le_div_iff₀ netDenominator_pos).mpr
  linarith [le_abs_self (∑ a, c a * y a)]

private theorem contraction_update_eq_sum (t : Tensor r n) (x : ModeVectors n)
    (j : Fin r) (v : Fin (n j) → ℝ) :
    Contraction t (Function.update x j v) =
      ∑ a : Fin (n j),
        (∑ b : FiberIndex n j, t (fiberEntry j b a) * coordinateProductExcept x j b) * v a := by
  classical
  unfold Contraction
  rw [sum_tensorIndex_eq_sum_fiber j, sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro b _
  change t (fiberEntry j b a) * coordinateProduct (Function.update x j v) (fiberEntry j b a) = _
  rw [coordinateProduct_split _ _ j, fiberEntry_same, Function.update_self, mul_assoc]
  congr 2
  unfold coordinateProductExcept
  apply prod_congr rfl
  intro k _
  rw [Function.update_of_ne k.property]
  exact congrArg (x k) (fiberEntry_other j b a k k.property)

/-- A bound on the dyadic product net controls the injective norm. -/
theorem injectiveNorm_le_of_dyadic {L : ℕ} (hn : ∀ j, 0 < n j)
    (hL : ∀ j, (n j : ℝ) * dyadic L ^ 2 ≤ 1 / 4) (t : Tensor r n) {B : ℝ}
    (hB : ∀ x : ModeVectors n, (∀ j, DyadicVector L (x j)) → |Contraction t x| ≤ B) :
    InjectiveNorm t ≤ netFactor ^ r * B := by
  classical
  have extendNet (s : Finset (Fin r)) (x : ModeVectors n) (hx : BallVectors x)
      (hnet : ∀ j ∉ s, DyadicVector L (x j)) : |Contraction t x| ≤ netFactor ^ s.card * B := by
    induction s using Finset.induction_on generalizing x with
    | empty => simpa using hB x (fun j ↦ hnet j (notMem_empty j))
    | @insert j s hj ih =>
      let c (a : Fin (n j)) := ∑ b : FiberIndex n j,
        t (fiberEntry j b a) * coordinateProductExcept x j b
      obtain ⟨y, hy, h⟩ := exists_dyadic_linear (hL j) c
      let z := Function.update x j y
      have hz : BallVectors z := by
        intro k
        by_cases hk : k = j
        · subst k
          simpa [z] using hy.1
        · simpa [z, Function.update_of_ne hk] using hx k
      have hnet' (k : Fin r) (hk : k ∉ s) : DyadicVector L (z k) := by
        by_cases he : k = j
        · subst k
          simpa [z] using hy
        · simpa [z, Function.update_of_ne he] using hnet k (by simp [he, hk])
      have hstep := h (x j) (hx j)
      rw [← contraction_update_eq_sum t x j (x j), Function.update_eq_self,
        ← contraction_update_eq_sum t x j y] at hstep
      have htotal := hstep.trans (mul_le_mul_of_nonneg_left (ih z hz hnet') netFactor_pos.le)
      simpa [card_insert_of_notMem hj, pow_succ, mul_comm netFactor, mul_assoc] using htotal
  apply injectiveNorm_le hn
  intro x hx
  simpa using extendNet univ x hx.ball (fun j h ↦ (h (mem_univ j)).elim)

end NLA.Statements.TR21

import NLA.TR21.DyadicGroups
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Summing the variance, pattern, and common penalties over dyadic levels. -/

open scoped BigOperators
open Finset

namespace NLA.Statements.TR21

variable {L r : ℕ} {n : Fin r → ℕ}

def levelMultiplicity (k : Fin (L + 1)) : ℕ := L + 1 - k.val

noncomputable def levelWeight (k : Fin (L + 1)) : ℝ :=
  dyadic k.val ^ 2 / (levelMultiplicity k : ℝ)

theorem levelMultiplicity_pos (k : Fin (L + 1)) : 0 < levelMultiplicity k := by
  unfold levelMultiplicity
  omega

theorem levelWeight_pos (k : Fin (L + 1)) : 0 < levelWeight k :=
  div_pos (pow_pos (dyadic_pos _) _) (Nat.cast_pos.mpr (levelMultiplicity_pos k))

theorem dyadic_sq (k : ℕ) : dyadic k ^ 2 = (1 / 4 : ℝ) ^ k := by
  rw [dyadic, pow_right_comm]
  norm_num

private theorem sum_shifted_geometric_le {L : ℕ} (a : Fin (L + 1)) (q : ℝ)
    (hq : 0 ≤ q) (hq' : q < 1) :
    (∑ k : Fin (L + 1), if a ≤ k then q ^ (k.val - a.val) else 0) ≤ (1 - q)⁻¹ := by
  classical
  rw [← sum_filter]
  let S := (univ : Finset (Fin (L + 1))).filter (fun k ↦ a ≤ k)
  let f (k : Fin (L + 1)) := k.val - a.val
  have hf : Set.InjOn f S := by
    intro j hj k hk h
    have hj' : a.val ≤ j.val := (mem_filter.mp hj).2
    have hk' : a.val ≤ k.val := (mem_filter.mp hk).2
    have heq : j.val - a.val = k.val - a.val := h
    ext
    omega
  change (∑ k ∈ S, q ^ f k) ≤ _
  rw [← sum_image (f := fun d : ℕ ↦ q ^ d) hf]
  exact ((summable_geometric_of_lt_one hq hq').sum_le_tsum (S.image f)
    (fun d _ ↦ pow_nonneg hq d)).trans_eq (tsum_geometric_of_lt_one hq hq')

/-- Consecutive weights have ratio m / (4(m − 1)) ≤ 1/2. -/
theorem levelWeight_next_le {a k : Fin (L + 1)} (h : k.val = a.val + 1) :
    levelWeight k ≤ levelWeight a * (1 / 2 : ℝ) := by
  have hma : 0 < (levelMultiplicity a : ℝ) := Nat.cast_pos.mpr (levelMultiplicity_pos a)
  have hmk : 0 < (levelMultiplicity k : ℝ) := Nat.cast_pos.mpr (levelMultiplicity_pos k)
  have hm : (levelMultiplicity a : ℝ) ≤ 2 * levelMultiplicity k := by
    exact_mod_cast (show levelMultiplicity a ≤ 2 * levelMultiplicity k by
      have := levelMultiplicity_pos k
      unfold levelMultiplicity at *
      omega)
  unfold levelWeight
  rw [dyadic_sq, dyadic_sq, h, pow_succ]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1 / 4 : ℝ) ^ a.val)]

private theorem levelWeight_mul_le {a k : Fin (L + 1)} (h : a ≤ k) :
    levelWeight k * levelMultiplicity a ≤ dyadic a.val ^ 2 * (1 / 2 : ℝ) ^ (k.val - a.val) := by
  have aux (d : ℕ) (j : Fin (L + 1)) (hj : j.val = a.val + d) :
      levelWeight j ≤ levelWeight a * (1 / 2 : ℝ) ^ d := by
    induction d generalizing j with
    | zero =>
      have heq : j = a := Fin.ext (by omega)
      simp [heq]
    | succ d ih =>
      let i : Fin (L + 1) := ⟨a.val + d, by omega⟩
      rw [pow_succ, ← mul_assoc]
      exact (levelWeight_next_le (a := i) (by simp [i, hj, Nat.add_assoc])).trans
        (mul_le_mul_of_nonneg_right (ih i rfl) (by norm_num))
  have hm : 0 < (levelMultiplicity a : ℝ) := Nat.cast_pos.mpr (levelMultiplicity_pos a)
  refine (mul_le_mul_of_nonneg_right (aux (k.val - a.val) k (by omega)) hm.le).trans_eq ?_
  unfold levelWeight
  field_simp

theorem sum_levelWeight_charge_le (a : Fin (L + 1)) :
    (∑ k : Fin (L + 1), if a ≤ k then levelWeight k * levelMultiplicity a else 0)
      ≤ 2 * dyadic a.val ^ 2 := by
  calc
    _ ≤ ∑ k : Fin (L + 1), if a ≤ k then dyadic a.val ^ 2 * (1 / 2 : ℝ) ^ (k.val - a.val) else 0 := by
      apply sum_le_sum
      intro k _
      by_cases h : a ≤ k
      · simpa [h] using levelWeight_mul_le h
      · simp [h]
    _ = dyadic a.val ^ 2 * ∑ k : Fin (L + 1), if a ≤ k then (1 / 2 : ℝ) ^ (k.val - a.val) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      split <;> simp_all
    _ ≤ _ := by
      have hgeom := sum_shifted_geometric_le a (1 / 2) (by norm_num) (by norm_num)
      have h : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rw [h] at hgeom
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hgeom (sq_nonneg (dyadic a.val))

theorem sum_levelWeight_le (L : ℕ) :
    ∑ k : Fin (L + 1), levelWeight k ≤ 2 / (L + 1 : ℕ) := by
  let a : Fin (L + 1) := 0
  have h := sum_levelWeight_charge_le a
  have ha : a.val = 0 := rfl
  have ham : levelMultiplicity a = L + 1 := by simp [levelMultiplicity, ha]
  have hak (k : Fin (L + 1)) : a ≤ k := Nat.zero_le k.val
  simp only [hak, if_true, ham, ha, dyadic_zero, one_pow, mul_one, ← sum_mul] at h
  exact (le_div_iff₀ (by positivity)).mpr h

theorem variancePenalty_le {N : ℕ} (hN : (4 : ℝ)^L ≤ 16 * N) (k : Fin (L + 1)) :
    (Real.cosh (levelMultiplicity k : ℝ) - 1) /
        ((levelMultiplicity k : ℝ) * dyadic k.val ^ 2) ≤ 64 * N := by
  let m := levelMultiplicity k
  have hm : 0 < m := levelMultiplicity_pos k
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le
    (Real.exp_one_lt_three.le.trans (by norm_num : (3 : ℝ) ≤ 4)) m
  rw [← Real.exp_nat_mul, mul_one] at hp
  have hc : Real.cosh (m : ℝ) - 1 ≤ Real.exp m := by
    rw [Real.cosh_eq]
    have hneg : -(m : ℝ) ≤ m := (neg_nonpos.mpr (by positivity)).trans (by positivity)
    have h := Real.exp_le_exp.mpr hneg
    linarith
  have hu := pow_pos (dyadic_pos k.val) 2
  calc
    _ ≤ Real.exp m / dyadic k.val ^ 2 := by
      change (Real.cosh (m : ℝ) - 1) / ((m : ℝ) * dyadic k.val ^ 2) ≤ _
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (hc.trans
          (le_mul_of_one_le_right (Real.exp_nonneg _) hm1))) hu.le
    _ ≤ (4 : ℝ) ^ m / dyadic k.val ^ 2 := div_le_div_of_nonneg_right hp hu.le
    _ = (4 : ℝ) ^ (L + 1) := by
      rw [dyadic_sq, one_div_pow, div_div_eq_mul_div, div_one, ← pow_add]
      congr 1
      dsimp [m, levelMultiplicity]
      omega
    _ ≤ _ := by rw [pow_succ]; linarith

private noncomputable def coordinateCharge (e : DyadicEncoding n L)
    (k : Fin (L + 1)) (p : Position n) : ℝ :=
  match e p with
  | none => 0
  | some (a, _) => if a ≤ k then levelMultiplicity a else 0

theorem neg_log_patternWeight (e : DyadicEncoding n L) (k : Fin (L + 1)) :
    -Real.log (patternWeight L k.val (patternPrefix e k)) =
      Real.log 16 * ∑ p : Position n, coordinateCharge e k p := by
  classical
  unfold patternWeight
  rw [Real.log_prod (fun _ _ ↦ (positionWeight_pos _ _ _).ne'),
    ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro p _
  cases h : e p with
  | none => simp [patternPrefix, coordinateCharge, positionWeight, h]
  | some ab =>
    obtain ⟨a, b⟩ := ab
    by_cases ha : a ≤ k <;>
      simp [patternPrefix, positionWeight, coordinateCharge, h, ha, levelMultiplicity, Real.log_pow]
    ring

theorem sum_pattern_penalty_le (e : DyadicEncoding n L) (he : BallVectors (encodedVectors e)) :
    (∑ k : Fin (L + 1), levelWeight k * -Real.log (patternWeight L k.val (patternPrefix e k))) ≤
      2 * (r : ℝ) * Real.log 16 := by
  classical
  have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  simp_rw [neg_log_patternWeight, ← mul_assoc, mul_comm (levelWeight _), mul_assoc, ← mul_sum]
  simp_rw [mul_sum univ (fun p ↦ coordinateCharge e _ p)]
  rw [sum_comm]
  calc
    _ ≤ Real.log 16 * ∑ p : Position n, 2 * (encodedVectors e p.1 p.2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hlog
      apply sum_le_sum
      intro p _
      cases h : e p with
      | none => simp [coordinateCharge, encodedVectors, h]
      | some ab =>
        obtain ⟨a, b⟩ := ab
        have hsq : (encodedVectors e p.1 p.2) ^ 2 = dyadic a.val ^ 2 := by
          rw [← sq_abs (encodedVectors e p.1 p.2)]
          simp [encodedVectors, h]
        rw [hsq]
        have hsum : (∑ k : Fin (L + 1), levelWeight k * coordinateCharge e k p) =
            ∑ k : Fin (L + 1), if a ≤ k then levelWeight k * levelMultiplicity a else 0 := by
          apply sum_congr rfl
          intro k _
          by_cases hk : a ≤ k <;> simp [coordinateCharge, h, hk]
        rw [hsum]
        exact sum_levelWeight_charge_le a
    _ ≤ _ := by
      rw [← mul_sum, Fintype.sum_sigma]
      have h := sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ ↦ he j)
      have hr' : (∑ j : Fin r, ∑ a : Fin (n j), encodedVectors e j a ^ 2) ≤ (r : ℝ) := by simpa using h
      nlinarith [mul_le_mul_of_nonneg_left hr' hlog]

theorem sum_common_penalty_le (r : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ (4 : ℝ)^L) :
    (∑ k : Fin (L + 1), levelWeight k *
      (3 * ((r : ℝ) * N) * (1 / 16 : ℝ) ^ levelMultiplicity k)) ≤ 4 * r := by
  have hpt (k : Fin (L + 1)) :
      (N : ℝ) * levelWeight k * (1 / 16 : ℝ)^levelMultiplicity k ≤
        (1 / 4 : ℝ) ^ (L - k.val) := by
    have hlevel : levelWeight k ≤ dyadic k.val ^ 2 :=
      div_le_self (sq_nonneg _) (by exact_mod_cast levelMultiplicity_pos k)
    have hpow : (4 : ℝ)^L * dyadic k.val ^ 2 = (4 : ℝ)^(L - k.val) := by
      rw [dyadic_sq, one_div_pow, one_div, ← pow_sub₀ (4 : ℝ) (by norm_num) (by omega : k.val ≤ L)]
    have hm : levelMultiplicity k = (L - k.val) + 1 := by
      unfold levelMultiplicity
      omega
    calc
      _ ≤ ((4 : ℝ)^L * dyadic k.val ^ 2) * (1 / 16 : ℝ)^levelMultiplicity k := by
        gcongr
        exact (levelWeight_pos k).le
      _ = (1 / 4 : ℝ) ^ (L - k.val) * (1 / 16 : ℝ) := by
        rw [hpow, hm, pow_succ, ← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)
  have hgeom : (∑ k : Fin (L + 1), (1 / 4 : ℝ) ^ (L - k.val)) ≤ 4 / 3 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    have hsub : (∑ k : Fin (L + 1), (1 / 4 : ℝ) ^ (L - (Fin.revPerm k).val)) =
        ∑ k : Fin (L + 1), (1 / 4 : ℝ) ^ k.val := by
      apply sum_congr rfl
      intro k _
      congr 1
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hsub]
    let j : Fin (L + 1) := 0
    have h := sum_shifted_geometric_le j (1 / 4) (by norm_num) (by norm_num)
    have hj (k : Fin (L + 1)) : j ≤ k := Nat.zero_le k.val
    simp only [hj, if_true] at h
    change (∑ k : Fin (L + 1), (1 / 4 : ℝ) ^ (k.val - 0)) ≤ _ at h
    simpa using h.trans_eq (by norm_num : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3)
  calc
    _ ≤ ∑ k : Fin (L + 1), (3 * (r : ℝ)) * (N * levelWeight k * (1 / 16 : ℝ)^levelMultiplicity k) := by
      apply sum_le_sum
      intro k _
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have h := (sum_le_sum (s := (univ : Finset (Fin (L + 1)))) (fun k _ ↦ hpt k)).trans hgeom
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * (r : ℝ) by positivity)]

end NLA.Statements.TR21

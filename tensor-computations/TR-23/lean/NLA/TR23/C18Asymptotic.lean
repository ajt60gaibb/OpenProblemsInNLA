import NLA.TR23.C18FiniteLower
import NLA.TR28.AverageFreeMod

/-! Explicit asymptotic extraction at rate 25/2 for the paired C18 tensor. -/

set_option maxRecDepth 100000

noncomputable section

namespace NLA.TR23.C18

open Filter
open scoped Topology

private theorem partnerBase_pos : 0 < partnerBase := by
  unfold partnerBase
  positivity

private theorem exact_rate_gap :
    0 < 54 * (Real.log 54 - Real.log (25 / 2)) - (65 / 64 : ℝ) * Real.log (partnerBase : ℝ) := by
  have hnat : (25 : ℕ)^192 * (72 : ℕ)^65 < (108 : ℕ)^192 := by decide +kernel
  have hcast : (25 : ℝ)^192 * (72 : ℝ)^65 < (108 : ℝ)^192 := by exact_mod_cast hnat
  have hlog := Real.log_lt_log (by positivity : 0 < (25 : ℝ)^192 * (72 : ℝ)^65) hcast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hp : partnerBase = 72 ^ 18 := by decide +kernel
  have h108 : Real.log 108 = Real.log 54 + Real.log 2 := by
    rw [show (108 : ℝ) = 54 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hp, Nat.cast_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
  rw [h108] at hlog
  norm_num at hlog ⊢
  linarith only [hlog]

private theorem balanced_log_card (t : ℕ) :
    0 < (TR28.balancedSet Letter t).card ∧
      (((54 * t : ℕ) : ℝ)) * Real.log 54 -
        (54 : ℝ)^2 * Real.log ((t : ℝ) + 1) ≤
          Real.log ((TR28.balancedSet Letter t).card : ℝ) := by
  have hM : 0 < Fintype.card Letter := by rw [letter_card]; decide
  have hcount : (54 : ℕ) ^ (54 * t) ≤
      (t + 1) ^ (54 * 54 : ℕ) * (TR28.balancedSet Letter t).card := by
    let A := (TR28.balancedSet Letter t).card
    change _ ≤ _ * A
    have hh := TR28.balancedSet_card_lower hM t
    change _ ≤ _ * A at hh
    rw [letter_card] at hh
    exact hh
  have hCard : 0 < (TR28.balancedSet Letter t).card := by
    by_contra! hz
    have hz' : (TR28.balancedSet Letter t).card = 0 := Nat.eq_zero_of_le_zero hz
    have hp : 0 < (54 : ℕ) ^ (54 * t) := Nat.pow_pos (by decide)
    simp only [hz', mul_zero] at hcount
    exact (not_le_of_gt hp) hcount
  have ht' : 0 < (t : ℝ) + 1 := by positivity
  have hCard' : 0 < ((TR28.balancedSet Letter t).card : ℝ) := Nat.cast_pos.mpr hCard
  have hcount' : (54 : ℝ) ^ (54 * t) ≤
      ((t : ℝ) + 1) ^ (54 * 54 : ℕ) * ((TR28.balancedSet Letter t).card : ℝ) := by
    exact_mod_cast hcount
  have hlog := Real.log_le_log (by positivity : 0 < (54 : ℝ) ^ (54 * t)) hcount'
  rw [Real.log_pow, Real.log_mul (pow_ne_zero _ ht'.ne') hCard'.ne', Real.log_pow] at hlog
  refine ⟨hCard, ?_⟩
  norm_num at hlog ⊢
  linarith only [hlog]

private theorem eventually_balanced_loss (g : ℝ) (hg : 0 < g) :
    ∀ᶠ t : ℕ in atTop, (54 : ℝ)^2 * Real.log ((t : ℝ) + 1) ≤ (t : ℝ) * (g / 2) := by
  let c := g / (4 * (54 : ℝ)^2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hnat : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun t : ℕ => (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hnat
  filter_upwards [hshift.eventually (Real.isLittleO_log_id_atTop.bound hc),
    eventually_gt_atTop (0 : ℕ)] with t hlog ht
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hlog' : Real.log ((t : ℝ) + 1) ≤ c * ((t : ℝ) + 1) := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (t : ℝ) + 1 by positivity),
      abs_of_nonneg (Real.log_nonneg (show 1 ≤ (t : ℝ) + 1 by linarith))] using hlog
  calc
    _ ≤ (54 : ℝ)^2 * (c * ((t : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = (g / 4) * ((t : ℝ) + 1) := by dsimp [c]; ring
    _ ≤ (g / 4) * (2 * (t : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- Arbitrarily large grouped powers of the literal paired C18 tensor admit
a coordinate restriction of size at least (25/2)^N. -/
theorem coordinate_subrank_growth (N₀ : ℕ) :
    ∃ N > N₀, ∃ r : ℕ, (25 / 2 : ℝ)^N ≤ (r : ℝ) ∧ CoordinateMatching N r := by
  let g := 54 * (Real.log 54 - Real.log (25 / 2)) -
      (65 / 64 : ℝ) * Real.log (partnerBase : ℝ)
  have hg : 0 < g := exact_rate_gap
  obtain ⟨T, hT⟩ := TR28.exists_large_fieldAverageFree 2 (by decide) (1 / 64) (by norm_num)
  let K := T + 24
  have hK : 0 < K := by dsimp [K]; omega
  let E := (65 / 64 : ℝ) * Real.log (2 * (K : ℝ)) + Real.log 2
  have hnat : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hgrow : Tendsto (fun t : ℕ => (t : ℝ) * (g / 2)) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (by positivity : 0 < g / 2)).mpr hnat
  obtain ⟨t, ht, hpoly, hE⟩ :=
    ((eventually_gt_atTop N₀).and ((eventually_balanced_loss g hg).and
      (hgrow.eventually_gt_atTop E))).exists
  have htpos : 0 < t := by omega
  let N := Fintype.card Letter * t
  have hN_eq : N = 54 * t := by dsimp [N]; rw [letter_card]
  have hN : N₀ < N := by rw [hN_eq]; omega
  let m := K * partnerBase ^ t
  have hmp : 0 < m := Nat.mul_pos hK (Nat.pow_pos partnerBase_pos)
  obtain ⟨p, hp, hpl, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul m hmp.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  have hKm : K ≤ m := Nat.le_mul_of_pos_right _ (Nat.pow_pos partnerBase_pos)
  have hplarge : 18 < p := (by dsimp [K]; omega : 18 < K).trans_le (hKm.trans hpl.le)
  have hpsize : 6 * partnerBase^t ≤ p :=
    (Nat.mul_le_mul_right _ (by dsimp [K]; omega : 6 ≤ K)).trans hpl.le
  obtain ⟨B, hBfree, hB, hBlog⟩ := hT p ((by dsimp [K]; omega : T ≤ K).trans (hKm.trans hpl.le))
  have hpu' : (p : ℝ) ≤ (2 * (K : ℝ)) * (partnerBase : ℝ)^t := by
    have h : (p : ℝ) ≤ 2 * ((K : ℝ) * (partnerBase : ℝ)^t) := by exact_mod_cast hpu
    linarith only [h]
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hc' : 0 < (partnerBase : ℝ) := Nat.cast_pos.mpr partnerBase_pos
  have hpLog := Real.log_le_log hp' hpu'
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hc'.ne'), Real.log_pow] at hpLog
  obtain ⟨r, hmatch, hmatchBound⟩ := finite_coordinate_lower htpos hplarge hpsize B hBfree
  obtain ⟨hA, hAlog⟩ := balanced_log_card t
  have hA' : 0 < ((TR28.balancedSet Letter t).card : ℝ) := Nat.cast_pos.mpr hA
  have hB' : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB
  have hz : 0 < ((TR28.balancedSet Letter t).card : ℝ) * (B.card : ℝ) / 2 := by positivity
  have hr' : 0 < (r : ℝ) := pos_of_mul_pos_left (hz.trans_le hmatchBound) (sq_nonneg _)
  have hlog := Real.log_le_log hz hmatchBound
  rw [Real.log_div (mul_ne_zero hA'.ne' hB'.ne') (by norm_num),
    Real.log_mul hA'.ne' hB'.ne', Real.log_mul hr'.ne' (pow_ne_zero _ hp'.ne'),
    Real.log_pow] at hlog
  have hscaled := mul_le_mul_of_nonneg_left hpLog (by norm_num : (0 : ℝ) ≤ 65 / 64)
  have hrate : ((N : ℕ) : ℝ) * Real.log (25 / 2) ≤ Real.log (r : ℝ) := by
    rw [hN_eq]
    dsimp [g] at hpoly hE
    dsimp [E] at hE
    push_cast at hAlog ⊢
    norm_num at hlog hBlog hscaled hpoly hE ⊢
    linarith only [hlog, hBlog, hAlog, hscaled, hpoly, hE]
  refine ⟨N, hN, r, ?_, hmatch⟩
  apply (Real.log_le_log_iff (by positivity : 0 < (25 / 2 : ℝ)^N) hr').mp
  rw [Real.log_pow]
  exact hrate

end NLA.TR23.C18

import NLA.TR23.BatchRank
import NLA.TR23.BinomialRate
import NLA.TR23.TaggedPower
import NLA.TR23.TargetBridge

namespace NLA.TR23

open Filter
open scoped BigOperators
open ThreeRank (RankLE diagonal)
open _root_.TR23.Exchange (TightCoord tightCoefficient)

noncomputable section

/-- A coordinate matching for the integer support tensor also matches the
complex coefficients in the exchange target. -/
theorem auxiliary_matching_cast {t q : ℕ} (f g j : Fin q → Fin t → TightCoord)
    (h : ∀ i a b, (∏ n, tightCoefficient (f i n) (g a n) (j b n)) =
      if i = a ∧ a = b then 1 else 0) :
    ∀ i a b, ThreeRank.power auxiliaryBlock t (f i) (g a) (j b) = diagonal (Fin q) i a b := by
  intro i a b
  have he := congrArg (Int.castRingHom ℂ) (h i a b)
  rw [map_prod] at he
  by_cases hdiag : i = a ∧ a = b <;>
    simpa [ThreeRank.power, auxiliaryBlock, diagonal, hdiag] using he

/-- The finite exchange and arbitrarily large auxiliary matchings give a
finite rank witness below the original real cutoff. -/
theorem xWitness_of_exchange_growth
    (hpow : ∀ N : ℕ, RankLE (ThreeRank.power (ThreeRank.directSum mainBlock auxiliaryBlock) N)
      ((N * 3 + 1) * ((N * 3 + 1) * 74 ^ N)))
    (hgrowth : ∀ N₀ : ℕ, ∃ t > N₀, ∃ q : ℕ, (25 / 2 : ℝ) ^ t ≤ q ∧
      ∃ f g j : Fin q → Fin t → TightCoord, ∀ i a b,
        ThreeRank.power auxiliaryBlock t (f i) (g a) (j b) = diagonal (Fin q) i a b) :
    xWitness ∈ sublevel cutoff := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ThreeRank.eventually_exchange_cost_lt
  obtain ⟨t, ht, q, hq, f, g, j, hdiag⟩ := hgrowth N₀
  have ht0 : 0 < t := (Nat.zero_le N₀).trans_lt ht
  have hq0 : 0 < q := Nat.cast_pos.mp ((by positivity : 0 < (25 / 2 : ℝ) ^ t).trans_le hq)
  let copies := (6 * t).choose t * q
  let cost := (18 * t + 1) * ((18 * t + 1) * 74 ^ (6 * t))
  have hc0 : 0 < copies := Nat.mul_pos (Nat.choose_pos (by omega)) hq0
  have hsplit : 5 * t + t = 6 * t := by omega
  have hbudget : (6 * t) * 3 + 1 = 18 * t + 1 := by omega
  have hR : RankLE (ThreeRank.power (ThreeRank.directSum mainBlock auxiliaryBlock) (5*t + t)) cost := by
    rw [hsplit]
    simpa only [hbudget, cost] using hpow (6 * t)
  have hbatch : RankLE (ThreeRank.batched (ThreeRank.power mainBlock (5 * t)) copies) cost := by
    have h := ThreeRank.rank_tagged_power hR f g j hdiag
    change RankLE (ThreeRank.batched (ThreeRank.power mainBlock (5 * t)) ((5 * t + t).choose t * q)) cost at h
    rw [hsplit] at h
    exact h
  let rate : ℝ := (62 : ℝ) ^ (5 * t)
  have hrate1 : 1 < rate := one_lt_pow₀ (by norm_num) (by omega)
  have hrate : (cost : ℝ) / copies < rate := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hc0)).mpr
    change (cost : ℝ) < (62 : ℝ) ^ (5 * t) * copies
    have hb : cost < 62 ^ (5 * t) * copies := by
      simpa only [cost, copies, Nat.mul_comm (62 ^ (5 * t))] using hN₀ t ht.le q hq
    exact_mod_cast hb
  obtain ⟨N, hN, r, hr, hrateN⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (ThreeRank.eventually_power_rank_of_batch hbatch hc0 hrate1 hrate)).exists
  exact xWitness_mem_of_grouped_rank (by omega) hN hr (by simpa only [rate, pow_mul] using hrateN)

end

end NLA.TR23

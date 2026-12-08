import NLA.TR23.C18Isolation

/-! The exact finite C18 matching bound after the shared-word collision estimate. -/

set_option maxRecDepth 100000

noncomputable section

namespace NLA.TR23.C18

open scoped BigOperators

private theorem collision_mass_le {t p : ℕ} [Fact p.Prime] (hp : 18 < p)
    (B : Finset (ZMod p)) (hL : (2 : ZMod p) ≠ 0) (hf : TR28.FieldAverageFree 2 B) :
    let N := Fintype.card Letter * t
    (∑ a ∈ potentialPairs t, (TR28.liveSamples B (fieldEdge a.1) ∩
      TR28.liveSamples B (fieldEdge a.2)).card) ≤
      (TR28.balancedSet Letter t).card * 3 * partnerBase ^ t * (B.card * p ^ (N - 1)) := by
  classical
  let N := Fintype.card Letter * t
  have hpair (a : Columns N × Columns N) (ha : a ∈ potentialPairs t) :
      (TR28.liveSamples B (fieldEdge a.1) ∩ TR28.liveSamples B (fieldEdge a.2)).card ≤
        B.card * p ^ (N - 1) := by
    obtain ⟨_, hne, hshare⟩ := mem_potentialPairs.mp ha
    have hcount := TR28.live_pair_card hL hf (fieldEdge_tight a.1) (fieldEdge_tight a.2)
      (sharesMode_field hshare)
    rw [hcount, ZMod.card]
    have hdim := difference_rank_pos hp hne
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.sub_le_sub_left hdim N))
  calc
    _ ≤ ∑ _a ∈ potentialPairs t, B.card * p ^ (N - 1) := Finset.sum_le_sum hpair
    _ = (potentialPairs t).card * (B.card * p ^ (N - 1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (potentialPairs_card_le t)

/-- A sufficiently large prime makes collision mass at most half of
survivor mass, leaving a coordinate diagonal of the displayed size. -/
theorem finite_coordinate_lower {t p : ℕ} [Fact p.Prime] (ht : 0 < t)
    (hp : 18 < p) (hsize : 6 * partnerBase ^ t ≤ p)
    (B : Finset (ZMod p)) (hf : TR28.FieldAverageFree 2 B) :
    ∃ r : ℕ, CoordinateMatching (Fintype.card Letter * t) r ∧
      ((TR28.balancedSet Letter t).card : ℝ) * (B.card : ℝ) / 2 ≤ (r : ℝ) * (p : ℝ) ^ 2 := by
  have hL : (2 : ZMod p) ≠ 0 := by
    intro hz
    have h := congrArg ZMod.val hz
    change (((2 : ℕ) : ZMod p)).val = (0 : ZMod p).val at h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h
    omega
  let N := Fintype.card Letter * t
  let A := (TR28.balancedSet Letter t).card
  let collision := ∑ a ∈ potentialPairs t,
    (TR28.liveSamples B (fieldEdge a.1) ∩ TR28.liveSamples B (fieldEdge a.2)).card
  have hN : 0 < N := Nat.mul_pos (by rw [letter_card]; decide) ht
  obtain ⟨r, hmatch, hcount⟩ := finite_isolation_count t B hL hf
  have hcount' : (A : ℝ) * ((B.card : ℝ) * (p : ℝ)^N) ≤
      (p : ℝ)^(N + 2) * (r : ℝ) + (collision : ℝ) := by
    rw [ZMod.card] at hcount
    exact_mod_cast hcount
  have hmass : (collision : ℝ) ≤
      (A : ℝ) * 3 * (partnerBase : ℝ)^t * ((B.card : ℝ) * (p : ℝ)^(N-1)) := by
    exact_mod_cast collision_mass_le hp B hL hf
  have hpow : (p : ℝ)^N = (p : ℝ)^(N-1) * (p : ℝ) := by
    calc
      _ = (p : ℝ)^(N - 1 + 1) := congrArg (fun k : ℕ => (p : ℝ)^k)
        (Nat.sub_add_cancel (show 1 ≤ N by omega)).symm
      _ = _ := pow_succ _ _
  have hsize' : 3 * (partnerBase : ℝ)^t ≤ (p : ℝ) / 2 := by
    have h' : 6 * (partnerBase : ℝ)^t ≤ (p : ℝ) := by exact_mod_cast hsize
    linarith only [h']
  have hhalf : (collision : ℝ) ≤ (A : ℝ) * ((B.card : ℝ) * (p : ℝ)^N) / 2 := by
    calc
      _ ≤ (A : ℝ) * (3 * (partnerBase : ℝ)^t) * ((B.card : ℝ) * (p : ℝ)^(N-1)) := by
        simpa only [mul_assoc] using hmass
      _ ≤ (A : ℝ) * ((p : ℝ) / 2) * ((B.card : ℝ) * (p : ℝ)^(N-1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize' (by positivity))
          (by positivity)
      _ = _ := by rw [hpow]; ring
  refine ⟨r, hmatch, ?_⟩
  have hP : 0 < (p : ℝ)^N := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  apply (mul_le_mul_iff_right₀ hP).mp
  calc
    _ = (A : ℝ) * ((B.card : ℝ) * (p : ℝ)^N) / 2 := by ring
    _ ≤ (p : ℝ)^(N + 2) * (r : ℝ) := by linarith only [hcount', hhalf]
    _ = _ := by rw [pow_add]; ring

end NLA.TR23.C18

import NLA.TR28.Isolate
import NLA.TR28.PartnerCount

/-! The finite all-support collision estimate and actual subrank certificate. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

private abbrev M {n : ℕ} (d : Fin n → ℕ) := Fintype.card (DickeSupport d)
private abbrev L {n : ℕ} (d : Fin n → ℕ) := modeCount d - 1
private abbrev DiffRank {n N : ℕ} {d : Fin n → ℕ} (I J : Columns d N) :=
  Module.finrank ℚ (collisionSpan I J)

private def pairMass {n N p : ℕ} [Fact p.Prime] {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (B : Finset (ZMod p)) (I J : Columns d N) : ℝ :=
  ((liveSamples B (fieldEdge hk I) ∩ liveSamples B (fieldEdge hk J)).card : ℝ)

private theorem pairMass_le {n N p : ℕ} [Fact p.Prime] {d : Fin n → ℕ}
    (hk : 0 < modeCount d) (B : Finset (ZMod p)) (hL : (L d : ZMod p) ≠ 0)
    (hB : FieldAverageFree (L d) B) {I J : Columns d N} (hshare : ShareMode I J)
    (hcut : DiffRank I J ≤ Module.finrank (ZMod p) (LinearMap.range
        (differenceMap (fieldEdge (K := ZMod p) hk I) (fieldEdge hk J)))) :
    pairMass hk B I J ≤ (B.card : ℝ) * (p : ℝ)^N *
      Real.exp (-(DiffRank I J : ℝ) * Real.log (p : ℝ)) := by
  let A := differenceMap (fieldEdge (K := ZMod p) hk I) (fieldEdge hk J)
  have hrank : DiffRank I J ≤ N := by
    have h := A.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at h
    change DiffRank I J ≤ Module.finrank (ZMod p) A.range at hcut
    omega
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hc := live_pair_card hL hB (edgeMatrix_cast_tight hk I) (edgeMatrix_cast_tight hk J)
    (shareMode_cast (K := ZMod p) hk hshare)
  change (liveSamples B (fieldEdge hk I) ∩ liveSamples B (fieldEdge hk J)).card =
    B.card * Fintype.card (ZMod p) ^ (N - Module.finrank (ZMod p) A.range) at hc
  unfold pairMass
  rw [hc, ZMod.card]
  push_cast
  calc
    (B.card : ℝ) * (p : ℝ) ^ (N - _) ≤ (B.card : ℝ) * (p : ℝ) ^ (N - DiffRank I J) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
      exact pow_le_pow_right₀ hp1 (Nat.sub_le_sub_left
        (show DiffRank I J ≤ Module.finrank (ZMod p) A.range from hcut) N)
    _ = _ := by
      rw [pow_sub₀ _ hp'.ne' hrank, mul_assoc, neg_mul, Real.exp_neg,
        ← Real.log_pow, Real.exp_log (pow_pos hp' (DiffRank I J))]

private theorem fixedSpanMass_le {n t p : ℕ} [Fact p.Prime] {d : Fin n → ℕ}
    (hk : 3 ≤ modeCount d) (hd : ∀ a, 0 < d a) (B : Finset (ZMod p))
    (hL : (L d : ZMod p) ≠ 0) (hB : FieldAverageFree (L d) B)
    {I : Columns d (M d * t)} (hI : I ∈ balancedSet (DickeSupport d) t)
    {V : Submodule ℚ (Fin (modeCount d) → ℚ)} (hV : V ∈ possibleCollisionSpans d)
    (T : Finset (Columns d (M d * t)))
    (hT : ∀ J ∈ T, collisionSpan I J = V ∧ ShareMode I J)
    (hcut : ∀ J : Columns d (M d * t), DiffRank I J ≤
      Module.finrank (ZMod p) (LinearMap.range (differenceMap
        (fieldEdge (K := ZMod p) (by omega : 0 < modeCount d) I) (fieldEdge (by omega : 0 < modeCount d) J))))
    (δ : ℝ) (hδ : 0 < δ) (hlog : ((M d * t : ℕ) : ℝ) * (collisionBeta d + δ) ≤ Real.log (p : ℝ)) :
    (∑ J ∈ T, pairMass (by omega : 0 < modeCount d) B I J) ≤
      (B.card : ℝ) * (p : ℝ)^(M d * t) * Real.exp (-((M d * t : ℕ) : ℝ) * δ) := by
  classical
  let N := M d * t
  let r := Module.finrank ℚ V
  let c := (B.card : ℝ) * (p : ℝ)^N
  have hc : 0 ≤ c := by positivity
  have hsub : T ⊆ exactSpanWords I V := by
    intro J hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT J hJ).1⟩
  have hcard : (T.card : ℝ) ≤ Real.exp ((N : ℝ) * (r : ℝ) * collisionBeta d) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (exactSpanWords_card_le hk hd I hI hV)
  have hdim : 1 ≤ r := by
    by_contra! hh
    have hz : Module.finrank ℚ V = 0 := by change r = 0; omega
    exact (mem_possibleCollisionSpans hV).1 (Submodule.finrank_eq_zero.mp hz)
  have hscale : (N : ℝ) * (r : ℝ) * collisionBeta d - (r : ℝ) * Real.log (p : ℝ)
      ≤ -(N : ℝ) * δ := by
    have hR : 1 ≤ (r : ℝ) := by exact_mod_cast hdim
    have hN : 0 ≤ (N : ℝ) := by positivity
    have hu := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (r : ℝ) by positivity)
    have hv := mul_nonneg (sub_nonneg.mpr hR) (mul_nonneg hN hδ.le)
    nlinarith
  calc
    _ ≤ ∑ _J ∈ T, c * Real.exp (-(r : ℝ) * Real.log (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro J hJ
      obtain ⟨hr, hshare⟩ := hT J hJ
      have hh := pairMass_le (by omega : 0 < modeCount d) B hL hB hshare (hcut J)
      have hrank : Module.finrank ℚ (collisionSpan I J) = r := congrArg (fun W : Submodule ℚ _ => Module.finrank ℚ W) hr
      simpa only [DiffRank, hrank] using hh
    _ = (T.card : ℝ) * (c * Real.exp (-(r : ℝ) * Real.log (p : ℝ))) := by simp
    _ ≤ Real.exp ((N : ℝ) * (r : ℝ) * collisionBeta d) *
        (c * Real.exp (-(r : ℝ) * Real.log (p : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hc (Real.exp_pos _).le)
    _ = c * Real.exp ((N : ℝ) * (r : ℝ) * collisionBeta d -
        (r : ℝ) * Real.log (p : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hscale) hc

private theorem allCollisionMass_le {n t p : ℕ} [Fact p.Prime] {d : Fin n → ℕ}
    (hk : 3 ≤ modeCount d) (hd : ∀ a, 0 < d a) (B : Finset (ZMod p))
    (hL : (L d : ZMod p) ≠ 0) (hB : FieldAverageFree (L d) B)
    (hcut : ∀ I J : Columns d (M d * t), DiffRank I J ≤
      Module.finrank (ZMod p) (LinearMap.range (differenceMap
        (fieldEdge (K := ZMod p) (by omega : 0 < modeCount d) I) (fieldEdge (by omega : 0 < modeCount d) J))))
    (δ : ℝ) (hδ : 0 < δ) (hlog : ((M d * t : ℕ) : ℝ) * (collisionBeta d + δ) ≤ Real.log (p : ℝ)) :
    (∑ x ∈ potentialPairs d t, pairMass (by omega : 0 < modeCount d) B x.1 x.2) ≤
      ((balancedSet (DickeSupport d) t).card : ℝ) * ((possibleCollisionSpans d).card : ℝ) *
        ((B.card : ℝ) * (p : ℝ)^(M d * t) * Real.exp (-((M d * t : ℕ) : ℝ) * δ)) := by
  classical
  have hk' : 0 < modeCount d := by omega
  let N := M d * t
  let C := (B.card : ℝ) * (p : ℝ)^N * Real.exp (-(N : ℝ) * δ)
  have hinner (I : Columns d N) (hI : I ∈ balancedSet (DickeSupport d) t) :
      (∑ J : Columns d N, if I ≠ J ∧ ShareMode I J then pairMass hk' B I J else 0) ≤
        ((possibleCollisionSpans d).card : ℝ) * C := by
    rw [← Finset.sum_filter]
    let S : Finset (Columns d N) := Finset.univ.filter (fun J => I ≠ J ∧ ShareMode I J)
    change (∑ J ∈ S, pairMass hk' B I J) ≤ _
    have hmap : ∀ J ∈ S, collisionSpan I J ∈ possibleCollisionSpans d := by
      intro J hJ
      obtain ⟨hne, hshare⟩ := (Finset.mem_filter.mp hJ).2
      exact collisionSpan_mem hk' hne hshare
    rw [← Finset.sum_fiberwise_of_maps_to hmap (pairMass hk' B I)]
    have hbound : (∑ V ∈ possibleCollisionSpans d,
        ∑ J ∈ S with collisionSpan I J = V, pairMass hk' B I J) ≤ ∑ _V ∈ possibleCollisionSpans d, C := by
      apply Finset.sum_le_sum
      intro V hV
      refine fixedSpanMass_le hk hd B hL hB hI hV _ ?_ (hcut I) δ hδ hlog
      intro J hJ
      exact ⟨(Finset.mem_filter.mp hJ).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2.2⟩
    simpa only [Finset.sum_const, nsmul_eq_mul] using hbound
  rw [potentialPairs, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  calc
    _ ≤ ∑ _I ∈ balancedSet (DickeSupport d) t, ((possibleCollisionSpans d).card : ℝ) * C :=
      Finset.sum_le_sum hinner
    _ = _ := by simp [C, N, mul_assoc]

/-- The finite estimate needed for the exact entropy lower bound, with fixed cutoff by format. -/
theorem exists_finite_hash_certificate {n : ℕ} {d : Fin n → ℕ}
    (hk : 3 ≤ modeCount d) (hd : ∀ a, 0 < d a) :
    ∃ P : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P < p → ∀ t : ℕ, 0 < t →
      ∀ δ : ℝ, 0 < δ → ∀ B : Finset (ZMod p), FieldAverageFree (L d) B →
      ((M d * t : ℕ) : ℝ) * (collisionBeta d + δ) ≤ Real.log (p : ℝ) →
      (1 - ((possibleCollisionSpans d).card : ℝ) * Real.exp (-((M d * t : ℕ) : ℝ) * δ)) *
        ((balancedSet (DickeSupport d) t).card : ℝ) * (B.card : ℝ) ≤
        (subrank d (M d * t) : ℝ) * (p : ℝ)^(L d) := by
  classical
  have hk' : 0 < modeCount d := by omega
  obtain ⟨P, hP⟩ := exists_dicke_hash_cutoff hk'
  refine ⟨max P (modeCount d), ?_⟩
  intro p _ hp t _ δ hδ B hB hlog
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hLp : L d < p := by have := (le_max_right P (modeCount d)).trans_lt hp; dsimp [L]; omega
  have hL : (L d : ZMod p) ≠ 0 := by
    intro he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hLp, ZMod.val_zero] at h
    dsimp [L] at h
    omega
  let N := M d * t
  have hcut := hP N p ((le_max_left _ _).trans_lt hp)
  have hsum := allCollisionMass_le hk hd B hL hB hcut δ hδ hlog
  have hc := finite_isolation_count (t := t) (by omega : 2 ≤ modeCount d) B hL hB
  have hcount :
      ((balancedSet (DickeSupport d) t).card : ℝ) * ((B.card : ℝ) * (p : ℝ)^N) ≤
        (p : ℝ)^(N + L d) * (subrank d N : ℝ) +
        ∑ x ∈ potentialPairs d t, pairMass hk' B x.1 x.2 := by
    rw [ZMod.card] at hc
    unfold pairMass
    exact_mod_cast hc
  let a : ℝ := (balancedSet (DickeSupport d) t).card
  let b : ℝ := B.card
  let k : ℝ := (possibleCollisionSpans d).card
  let e := Real.exp (-(N : ℝ) * δ)
  apply (mul_le_mul_iff_right₀ (pow_pos hp' N)).mp
  calc
    _ = a * (b * (p : ℝ)^N) - a * k * (b * (p : ℝ)^N * e) := by
      change (p : ℝ)^N * ((1 - k * e) * a * b) = _
      ring
    _ ≤ (p : ℝ)^(N + L d) * (subrank d N : ℝ) :=
      (sub_le_iff_le_add).2 (hcount.trans (add_le_add_right hsum _))
    _ = _ := by rw [pow_add]; ring

end NLA.TR28

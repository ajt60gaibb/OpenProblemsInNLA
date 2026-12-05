import AC04Rate
import AC04CrossExponent
import OAI.LinearAlgebra.MatrixExponent.FieldFormula
import AC04Target

namespace AlgebraicComplexity.Examples

open Tensor Filter
open scoped Topology

variable (K : Type*) [Field K]

private def pad : (Fin 3 → K) →ₗ[K] (CWIndex 2 → K) where
  toFun f
    | .zero => f 0
    | .middle i => f i.succ
    | .last => 0
  map_add' _ _ := by funext i; cases i <;> simp
  map_smul' _ _ := by funext i; cases i <;> simp

private theorem pad_single_zero :
    pad K (Pi.single 0 1) = cwZeroVector K 2 := by
  funext i
  cases i <;> simp [pad, cwBasis]

private theorem pad_single_middle (i : Fin 2) :
    pad K (Pi.single i.succ 1) = cwMiddleVector K 2 i := by
  funext j
  cases j <;> simp [pad, cwBasis, Pi.single_apply]

private theorem pad_pure (a b c : Fin 3 → K) :
    map (fun _ ↦ pad K) (pure (K := K) (ofLegs a b c)) =
      pure (K := K) (ofLegs (pad K a) (pad K b) (pad K c)) := by
  rw [Tensor.map_pure]
  congr 1
  funext leg
  cases leg <;> rfl

private theorem map_canonicalSmallCW :
    map (fun _ ↦ pad K) (canonicalSmallCW K) = ∑ i : Fin 2, cwMiddle K 2 i := by
  simp only [canonicalSmallCW, map_sum, map_add, pad_pure, pad_single_zero,
    pad_single_middle, cwMiddle_eq_pure]

private theorem easy_isomorphic_padded :
    Isomorphic (easyPartitionedTensor K 2).realize (∑ i : Fin 2, cwMiddle K 2 i) := by
  classical
  refine ⟨cwPartitionSpaceEquiv K 2, ?_⟩
  change map (cwPartitionMap K 2) (easyPartitionedTensor K 2).realize = _
  unfold PartitionedTensor.realize realizePartition
  rw [map_sum]
  change (∑ s ∈ easyBlockSupport, _) = _
  calc
    (∑ s ∈ easyBlockSupport,
        map (cwPartitionMap K 2)
          (map (blockInclude (K := K) (V := CWPartitionBlockSpace K 2) s)
            ((easyPartitionedTensor K 2).constituent s))) =
        ∑ s ∈ easyBlockSupport, cwAmbientBlockConstituent K 2 s := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [← LinearMap.comp_apply, ← map_comp]
          exact map_cwSupportedConstituent K 2 ⟨s, easyBlockSupport_subset_cwBlockSupport hs⟩
    _ = ∑ i : Fin 2, cwMiddle K 2 i := by
      rw [sum_easyBlockSupport]
      simp only [cwAmbientBlockConstituent, cw011, cw101, cw110,
        cwBlockAddress, ofLegs, cwMiddle]
      simp_rw [Finset.sum_add_distrib]
      abel

theorem three_lt_asymptoticRank_canonicalSmallCW :
    3 < asymptoticRank (canonicalSmallCW K) := by
  have hrest : Restricts (canonicalSmallCW K) (∑ i : Fin 2, cwMiddle K 2 i) :=
    ⟨fun _ ↦ pad K, map_canonicalSmallCW K⟩
  have hle := asymptoticRank_restricts_le (hrest.trans (easy_isomorphic_padded K).symm.restricts)
  have homega := two_lt_omega_of_formalDivision_lower K
    (OAI.LinearAlgebra.MatrixExponent.omega_eq K).ge
  have heasy : 3 < easyRank K 2 :=
    lt_of_not_ge (fun h ↦ (not_le_of_gt homega) (omega_le_two_of_easyRank_le_three K h))
  exact heasy.trans_le hle

/-- The actual rank roots of the AC-04 tensor converge to a limit strictly
greater than three. -/
theorem canonicalSmallCW_limit_gt_three :
    ∃ r : ℝ, 3 < r ∧
      Tendsto (Growth.nthRootSeq fun n ↦ (rankPowerSequence (canonicalSmallCW ℂ) n : ℝ))
        atTop (𝓝 r) := by
  let T := canonicalSmallCW ℂ
  let a := rankPowerSequence T
  have hgt : 3 < asymptoticRank T := three_lt_asymptoticRank_canonicalSmallCW ℂ
  have hone (m : ℕ) : 1 ≤ a m := by
    by_contra! hm
    have hz : a m = 0 := by omega
    have hz' : ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (1 : ℝ) * (1 : ℝ) ^ n := by
      apply eventually_atTop.mpr
      refine ⟨m, fun n hn ↦ ?_⟩
      have hs := rankPowerSequence_add_le T m (n - m)
      change a (m + (n - m)) ≤ a m * a (n - m) at hs
      rw [Nat.add_sub_of_le hn, hz, zero_mul] at hs
      simp [Nat.eq_zero_of_le_zero hs]
    have hle : asymptoticRank T ≤ 1 :=
      asymptoticRank_le (Growth.ExponentialBound.of_eventually zero_lt_one zero_lt_one hz')
    linarith
  have hsub : Growth.Submultiplicative (fun n ↦ (a n : ℝ)) := by
    intro m n
    change (rankPowerSequence T (m + n) : ℝ) ≤
      (rankPowerSequence T m : ℝ) * (rankPowerSequence T n : ℝ)
    exact_mod_cast rankPowerSequence_add_le T m n
  have hlim := hsub.tendsto_nthRootSeq
    (fun n ↦ by exact_mod_cast Nat.zero_lt_of_lt (hone n)) zero_lt_one
    (fun n ↦ by simpa only [one_pow] using (show (1 : ℝ) ≤ (a n : ℝ) by exact_mod_cast hone n))
  have hrate := Growth.exponentialRate_eq_submultiplicativeLimit hone (rankPowerSequence_add_le T)
  refine ⟨asymptoticRank T, hgt, ?_⟩
  change Tendsto (Growth.nthRootSeq fun n ↦ (a n : ℝ)) atTop (𝓝 (Growth.exponentialRate a))
  rw [hrate]
  exact hlim

theorem canonicalSmallCW_no_limit_three :
    ¬ Tendsto (Growth.nthRootSeq fun n ↦ (rankPowerSequence (canonicalSmallCW ℂ) n : ℝ))
      atTop (𝓝 3) := by
  obtain ⟨r, hr, hlim⟩ := canonicalSmallCW_limit_gt_three
  exact fun h ↦ (ne_of_gt hr) (tendsto_nhds_unique hlim h)

#print axioms canonicalSmallCW_limit_gt_three
#print axioms canonicalSmallCW_no_limit_three

end AlgebraicComplexity.Examples

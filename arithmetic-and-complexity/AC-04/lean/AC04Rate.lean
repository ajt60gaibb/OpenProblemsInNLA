/-
Based on the easy Coppersmith--Winograd hashing proof by Thomas Dybdahl Ahle,
Apache-2.0, at d3fece88a24d632dc4dd5f1c53102e68cac4e381.
The generalized rate retains the asymptotic rank of the actual input tensor.
-/
import AlgebraicComplexity.Examples.CoppersmithWinogradEasyHashing

namespace AlgebraicComplexity.Examples

open AlgebraicComplexity Tensor
open scoped BigOperators
universe u
variable (K : Type u) [Field K] (q k : ℕ)

noncomputable abbrev easyRank : ℝ :=
  Tensor.asymptoticRank (easyPartitionedTensor K q).realize

theorem exists_prime_easyPower_asymptoticRank_bound
    (hq : 0 < q) (hk : 0 < k) :
    ∃ M copies : ℕ,
      M.Prime ∧ 12 * 4 ^ k < M ∧ M ≤ 24 * 4 ^ k ∧
        27 ^ k * rothNumberNat (M / 2) ≤ 6 * k ^ 2 * (M * M) * copies ∧
          (copies : ℝ) * (((q ^ k) * (q ^ k) * (q ^ k) : ℕ) : ℝ) ^
              (omega K / 3) ≤ (easyRank K q) ^ (easyEqualTypeDepth k + 1) := by
  have hsize : 12 * 4 ^ k ≠ 0 := by positivity
  obtain ⟨M, hprime, hlower, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul (12 * 4 ^ k) hsize
  letI : Fact M.Prime := ⟨hprime⟩
  have hM : 3 ≤ M := by
    have hpow : 0 < 4 ^ k := pow_pos (by norm_num) k
    omega
  letI : NeZero (2 : ZMod M) := neZero_two_zmod_of_three_le hM
  obtain ⟨B, hBcard, hB⟩ := exists_threeAPFree_zmod_half M
  obtain ⟨seed, hcount, hrestrict⟩ :=
    exists_easyPower_squareExtraction_of_fieldCard K q k B hB (by
      simpa only [ZMod.card] using hlower.le)
  let addresses := (easyPartitionHashEncoding (R := ZMod M)).legwiseIsolatedPowerAddresses
    (easyEqualTypeDepth k) (easyEqualTypeWords k) B seed
  have hcount' : 3 * (easyEqualTypeWords k).card * Fintype.card B ≤
      4 * (M * M) * addresses.card := by
    simpa [addresses, ZMod.card] using hcount
  have hcopies := easyCopies_lower_of_hashingCount
    (k := k) (M := M) (copies := addresses.card) (B := B) hk hcount'
  have hasi := (asymptoticSumInequality K) addresses _
    (Tensor.power (easyPartitionedTensor K q).realize (easyEqualTypeDepth k + 1))
    (fun _ ↦ q ^ k) (fun _ ↦ q ^ k) (fun _ ↦ q ^ k)
    (fun _ ↦ pow_pos hq k) (fun _ ↦ pow_pos hq k) (fun _ ↦ pow_pos hq k)
    (PolynomialDegenerates.of_restricts hrestrict)
  have hpower := asymptoticRank_power_le (easyPartitionedTensor K q).realize
    (easyEqualTypeDepth k + 1)
  refine ⟨M, addresses.card, hprime, hlower, ?_, ?_, ?_⟩
  · calc
      M ≤ 2 * (12 * 4 ^ k) := hupper
      _ = 24 * 4 ^ k := by ring
  · simpa only [Fintype.card_coe, hBcard] using hcopies
  · simpa only [asymptoticSum_const, Fintype.card_coe] using hasi.trans hpower

theorem easyPower_asymptoticRank_rate_inequality (hq : 0 < q) (hk : 0 < k) :
    (((27 : ℝ) / 4 * (q : ℝ) ^ omega K) ^ k) ≤
      easyCWSubexponentialLoss k * (easyRank K q ^ 3) ^ k := by
  obtain ⟨M, copies, _hprime, hlower, hupper, hcopies, hasi⟩ :=
    exists_prime_easyPower_asymptoticRank_bound K q k hq hk
  have hEasyRank : 0 ≤ easyRank K q := Tensor.asymptoticRank_nonneg _
  have hM : 3 ≤ M := by
    have hpow : 0 < 4 ^ k := pow_pos (by norm_num) k
    omega
  have hMUpper : (M : ℝ) ≤ 24 * (4 : ℝ) ^ k := by exact_mod_cast hupper
  have hhalfPos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) := by
    have hpos : 0 < M / 2 := by omega
    exact_mod_cast hpos
  have hhalfUpper : ((M / 2 : ℕ) : ℝ) ≤ 12 * (4 : ℝ) ^ (1 * k) := by
    have hnat : M / 2 ≤ 12 * 4 ^ k := by omega
    calc
      ((M / 2 : ℕ) : ℝ) ≤ ((12 * 4 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 12 * (4 : ℝ) ^ (1 * k) := by rw [one_mul]; push_cast; ring
  have hsqrt := Growth.sqrt_log_le_mul_sqrt_succ (x := ((M / 2 : ℕ) : ℝ)) (c := 12)
    (G := 4) (s := 4) (m := 1) (k := k) hhalfPos (by norm_num) (by norm_num)
    (by norm_num) hhalfUpper (by norm_num) (by norm_num)
  have ht : 4 * √(Real.log ((M / 2 : ℕ) : ℝ)) ≤ 16 * √(((k + 1 : ℕ) : ℝ)) := by
    linarith
  have hcopiesReal : (27 : ℝ) ^ k * (rothNumberNat (M / 2) : ℝ) ≤
      6 * (k : ℝ) ^ 2 * ((M : ℝ) * (M : ℝ)) * (copies : ℝ) := by
    exact_mod_cast hcopies
  have hasiReal : (copies : ℝ) * (((q : ℝ) ^ omega K) ^ k) ≤
      (easyRank K q ^ 3) ^ k := by
    simpa only [easyCubeVolume_rpow_omega_div_three K q k hq,
      easyEqualTypeDepth_add_one hk, ← pow_mul] using hasi
  have hcnt : (27 : ℝ) ^ k * (((q : ℝ) ^ omega K) ^ k) *
      (rothNumberNat (M / 2) : ℝ) ≤
        6 * (k : ℝ) ^ 2 * (easyRank K q ^ 3) ^ k * ((M : ℝ) * (M : ℝ)) := by
    calc
      (27 : ℝ) ^ k * (((q : ℝ) ^ omega K) ^ k) * (rothNumberNat (M / 2) : ℝ)
          = (27 : ℝ) ^ k * (rothNumberNat (M / 2) : ℝ) *
              (((q : ℝ) ^ omega K) ^ k) := by ring
      _ ≤ 6 * (k : ℝ) ^ 2 * ((M : ℝ) * (M : ℝ)) * (copies : ℝ) *
              (((q : ℝ) ^ omega K) ^ k) :=
        mul_le_mul_of_nonneg_right hcopiesReal (by positivity)
      _ = 6 * (k : ℝ) ^ 2 * ((M : ℝ) * (M : ℝ)) *
              ((copies : ℝ) * (((q : ℝ) ^ omega K) ^ k)) := by ring
      _ ≤ 6 * (k : ℝ) ^ 2 * ((M : ℝ) * (M : ℝ)) *
              (easyRank K q ^ 3) ^ k :=
        mul_le_mul_of_nonneg_left hasiReal (by positivity)
      _ = 6 * (k : ℝ) ^ 2 * (easyRank K q ^ 3) ^ k *
              ((M : ℝ) * (M : ℝ)) := by ring
  have hrate := Growth.le_mul_exp_of_mul_rothNumberNat_le (M := M)
    (a := (27 : ℝ) ^ k * (((q : ℝ) ^ omega K) ^ k))
    (b := 6 * (k : ℝ) ^ 2 * (easyRank K q ^ 3) ^ k)
    (U := 24 * (4 : ℝ) ^ k) (t := 16 * √(((k + 1 : ℕ) : ℝ)))
    (by omega) (by positivity) (by positivity) hMUpper ht hcnt
  rw [mul_pow, div_pow, div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) k)).mpr
  calc
    (27 : ℝ) ^ k * (((q : ℝ) ^ omega K) ^ k) ≤
        3 * (6 * (k : ℝ) ^ 2 * (easyRank K q ^ 3) ^ k) *
          (24 * (4 : ℝ) ^ k) * Real.exp (16 * √(((k + 1 : ℕ) : ℝ))) := hrate
    _ = easyCWSubexponentialLoss k * (easyRank K q ^ 3) ^ k *
          (4 : ℝ) ^ k := by
      unfold easyCWSubexponentialLoss
      ring

/-- The limiting scalar inequality of the first (three-constituent) Coppersmith--Winograd
construction.  No asymptotic notation remains: the explicit polynomial and Behrend losses are
removed by the reusable subexponential-rate lemma. -/
theorem easyCW_asymptoticRank_inequality (hq : 0 < q) :
    (27 : ℝ) / 4 * (q : ℝ) ^ omega K ≤ (easyRank K q ^ 3) := by
  apply Growth.le_of_pow_succ_le_subexponential_mul_pow_succ
    (pow_nonneg (Tensor.asymptoticRank_nonneg (easyPartitionedTensor K q).realize) 3)
    easyCWSubexponentialLoss_subexponential
  intro n
  exact easyPower_asymptoticRank_rate_inequality K q (n + 1) hq (by omega)

theorem omega_le_two_of_easyRank_le_three (h : easyRank K 2 ≤ 3) : omega K ≤ 2 := by
  have hrate := easyCW_asymptoticRank_inequality K 2 (by decide)
  have hpow : easyRank K 2 ^ 3 ≤ (3 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Tensor.asymptoticRank_nonneg _) h 3
  have hsmall : (2 : ℝ) ^ omega K ≤ 4 := by
    norm_num at hrate hpow
    linarith
  apply (Real.rpow_le_rpow_left_iff (by norm_num : 1 < (2 : ℝ))).mp
  calc
    (2 : ℝ) ^ omega K ≤ 4 := hsmall
    _ = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num

#print axioms omega_le_two_of_easyRank_le_three

end AlgebraicComplexity.Examples

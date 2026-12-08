import NLA.TR28.Power
import NLA.TR28.Upper

/-! The asymptotic subrank limit and its reduction to finite lower certificates. -/

noncomputable section

namespace NLA.TR28

open Filter
open scoped BigOperators Topology

/-- The normalized real logarithm of subrank at one exponent. -/
def logRate {n : ℕ} (d : Fin n → ℕ) (N : ℕ) : ℝ :=
  Real.log (subrank d N : ℝ) / (N : ℝ)

theorem modeCount_ge_alphabet {n : ℕ} {d : Fin n → ℕ} (hd : ∀ a, 0 < d a) :
    n ≤ modeCount d := by
  calc
    n = ∑ _ : Fin n, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun a _ => hd a)

theorem subrank_pos {n : ℕ} (d : Fin n → ℕ) (hk : 2 ≤ modeCount d) (N : ℕ) :
    0 < subrank d N :=
  (subrank_isGreatest d hk N).2 (canRestrict_one d N ⟨0, by omega⟩)

private theorem negLog_subadditive {n : ℕ} (d : Fin n → ℕ) (hk : 2 ≤ modeCount d) :
    Subadditive (fun N : ℕ => -Real.log (subrank d N : ℝ)) := by
  intro N M
  have hp (j) : 0 < (subrank d j : ℝ) := Nat.cast_pos.mpr (subrank_pos d hk j)
  have hm : (subrank d N : ℝ) * (subrank d M : ℝ) ≤ (subrank d (N + M) : ℝ) := by
    exact_mod_cast subrank_mul_le_add d hk N M
  have hl := Real.log_le_log (mul_pos (hp N) (hp M)) hm
  rw [Real.log_mul (hp N).ne' (hp M).ne'] at hl
  dsimp
  linarith

private theorem negLog_bddBelow {n : ℕ} (d : Fin n → ℕ) (hn : 2 ≤ n) (hk : 2 ≤ modeCount d) :
    BddBelow (Set.range (fun N : ℕ => -Real.log (subrank d N : ℝ) / (N : ℝ))) := by
  refine ⟨-Real.log (n : ℝ), ?_⟩
  rintro _ ⟨N, rfl⟩
  by_cases hN : N = 0
  · subst N
    simp only [Nat.cast_zero, div_zero, neg_nonpos]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hp : 0 < (subrank d N : ℝ) := Nat.cast_pos.mpr (subrank_pos d hk N)
  have hb : (subrank d N : ℝ) ≤ (n : ℝ) ^ N := by
    exact_mod_cast canRestrict_le_modeDimension hk (subrank_isGreatest d hk N).1
  have hl := Real.log_le_log hp hb
  rw [Real.log_pow] at hl
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr
  linarith

/-- The log-rate limit exists and is at least every finite log-rate. -/
theorem logRate_tendsto {n : ℕ} (d : Fin n → ℕ) (hn : 2 ≤ n) (hk : 2 ≤ modeCount d) :
    ∃ L : ℝ, Tendsto (fun m : ℕ => logRate d (m + 1)) atTop (nhds L) ∧
      ∀ N : ℕ, 0 < N → logRate d N ≤ L := by
  let u (N : ℕ) := -Real.log (subrank d N : ℝ)
  have hs : Subadditive u := negLog_subadditive d hk
  have hb : BddBelow (Set.range (fun N : ℕ => u N / (N : ℝ))) := negLog_bddBelow d hn hk
  refine ⟨-hs.lim, ?_, fun N hN => ?_⟩
  · have ht := (hs.tendsto_lim hb).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, u, logRate, neg_div] using ht.neg
  · simpa [u, logRate, neg_div] using neg_le_neg (hs.lim_le_div hb hN.ne')

private theorem logRate_le_upper {n N : ℕ} {d : Fin n → ℕ}
    (hk : 2 ≤ modeCount d) (hd : ∀ a, 0 < d a) (hN : 0 < N) :
    logRate d N ≤ entropy d + Real.log (modeCount d : ℝ) / (N : ℝ) := by
  have hq := canRestrict_le_exp hk hd (subrank_isGreatest d hk N).1
  have hp : 0 < (subrank d N : ℝ) := Nat.cast_pos.mpr (subrank_pos d hk N)
  have hkc : 0 < (modeCount d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := Real.log_le_log hp hq
  rw [Real.log_mul hkc.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  unfold logRate
  have hnc : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  apply (div_le_iff₀ hnc).mpr
  calc
    _ ≤ Real.log (modeCount d : ℝ) + (N : ℝ) * entropy d := hl
    _ = (entropy d + Real.log (modeCount d : ℝ) / (N : ℝ)) * (N : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hnc.ne']
      ring

private theorem upperRate_tendsto {n : ℕ} (d : Fin n → ℕ) :
    Tendsto (fun m : ℕ => entropy d + Real.log (modeCount d : ℝ) / ((m + 1 : ℕ) : ℝ))
      atTop (nhds (entropy d)) := by
  have hn : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hi := tendsto_inv_atTop_zero.comp hn
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, add_zero] using
    tendsto_const_nhds.add (tendsto_const_nhds.mul hi :
      Tendsto (fun m => Real.log (modeCount d : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) atTop (nhds (_ * 0)))

/-- Enough finite lower certificates force the limiting logarithm to equal entropy. -/
theorem tendsto_of_lowerRates {n : ℕ} (d : Fin n → ℕ) (hn : 2 ≤ n) (hd : ∀ a, 0 < d a)
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ entropy d - ε ≤ logRate d N) :
    Tendsto (fun m : ℕ => (subrank d (m + 1) : ℝ) ^ ((1 : ℝ) / (m + 1 : ℕ)))
      atTop (nhds ((2 : ℝ) ^ binaryEntropy d)) := by
  have hk : 2 ≤ modeCount d := hn.trans (modeCount_ge_alphabet hd)
  obtain ⟨L, hL, hsup⟩ := logRate_tendsto d hn hk
  have hle : L ≤ entropy d :=
    le_of_tendsto_of_tendsto' hL (upperRate_tendsto d) (fun _ => logRate_le_upper hk hd (by omega))
  have hge : entropy d ≤ L := by
    by_contra! h
    obtain ⟨N, hN, hl⟩ := hlower ((entropy d - L) / 2) (by linarith)
    have := hsup N hN
    linarith
  have he : L = entropy d := le_antisymm hle hge
  rw [he] at hL
  rw [← exp_entropy_eq]
  have ht := Real.continuous_exp.continuousAt.tendsto.comp hL
  convert ht using 1
  funext m
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (subrank_pos d hk _))]
  simp [logRate, div_eq_mul_inv]

end NLA.TR28

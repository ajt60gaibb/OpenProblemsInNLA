import NLA.TR28.AverageFreeMod
import NLA.TR28.BalancedType
import NLA.TR28.DickeSupport
import NLA.TR28.Limits

/-! The finite hash certificate implies the asymptotic Dicke entropy lower bound.
Bertrand's postulate allows a prime within a fixed logarithmic error of the
chosen scale. The balanced-type loss is polynomial and the average-free loss
can be made arbitrarily small. -/

noncomputable section

namespace NLA.TR28

open Filter
open scoped Topology

private theorem prime_log_window (x : ℝ) (hx : 0 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ Real.exp x < (p : ℝ) ∧ Real.log (p : ℝ) ≤ x + Real.log 4 := by
  let m := ⌈Real.exp x⌉₊
  have hm : m ≠ 0 := by
    have h : 1 ≤ m := Nat.one_le_ceil_iff.mpr (Real.exp_pos x)
    omega
  obtain ⟨p, hp, hmp, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  refine ⟨p, hp, (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hmp), ?_⟩
  have hmupper : (m : ℝ) ≤ 2 * Real.exp x := by
    have hmceil := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have hOne := Real.one_le_exp hx
    dsimp [m]
    linarith
  have hupper' : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hupper
  have hple : (p : ℝ) ≤ 4 * Real.exp x := by linarith
  have hl := Real.log_le_log hp' hple
  rw [Real.log_mul (by norm_num) (Real.exp_pos x).ne', Real.log_exp] at hl
  linarith

private theorem balanced_log_card {Ω : Type*} [Fintype Ω]
    (hM : 0 < Fintype.card Ω) (t : ℕ) :
    let M := Fintype.card Ω
    0 < (balancedSet Ω t).card ∧
      ((M * t : ℕ) : ℝ) * Real.log (M : ℝ) -
        (M : ℝ) ^ 2 * Real.log ((t : ℝ) + 1) ≤ Real.log ((balancedSet Ω t).card : ℝ) := by
  let M := Fintype.card Ω
  have hcount := balancedSet_card_lower hM t
  have hCard : 0 < (balancedSet Ω t).card := by
    by_contra! hz
    have hz' : (balancedSet Ω t).card = 0 := Nat.eq_zero_of_le_zero hz
    have hp : 0 < M ^ (M * t) := Nat.pow_pos hM
    simp only [hz', mul_zero] at hcount
    exact (not_le_of_gt hp) hcount
  have hMt : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht' : 0 < (t : ℝ) + 1 := by positivity
  have hCard' : 0 < ((balancedSet Ω t).card : ℝ) := Nat.cast_pos.mpr hCard
  have hcount' : (M : ℝ) ^ (M * t) ≤
      ((t : ℝ) + 1) ^ (M * M) * ((balancedSet Ω t).card : ℝ) := by
    exact_mod_cast hcount
  have hlog := Real.log_le_log (pow_pos hMt _) hcount'
  rw [Real.log_pow, Real.log_mul (pow_ne_zero _ ht'.ne') hCard'.ne', Real.log_pow,
    Nat.cast_mul, ← pow_two] at hlog
  have hlog' : ((M * t : ℕ) : ℝ) * Real.log (M : ℝ) ≤
      (M : ℝ) ^ 2 * Real.log ((t : ℝ) + 1) + Real.log ((balancedSet Ω t).card : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hlog
  exact ⟨hCard, by linarith⟩

private theorem eventually_log_loss (M : ℕ) (hM : 0 < M) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, (M : ℝ) ^ 2 * Real.log ((t : ℝ) + 1) ≤
      ((M * t : ℕ) : ℝ) * a := by
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let c := a / (2 * (M : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hnat : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun t : ℕ => (t : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hnat.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hshift.eventually (Real.isLittleO_log_id_atTop.bound hc),
    eventually_gt_atTop (0 : ℕ)] with t hlog ht
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ht.ne')
  have hlog' : Real.log ((t : ℝ) + 1) ≤ c * ((t : ℝ) + 1) := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (t : ℝ) + 1 by positivity),
      abs_of_nonneg (Real.log_nonneg (show 1 ≤ (t : ℝ) + 1 by linarith))] using hlog
  have hcM : (M : ℝ) ^ 2 * c = (M : ℝ) * a / 2 := by
    dsimp [c]
    field_simp
  calc
    _ ≤ (M : ℝ) ^ 2 * (c * ((t : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlog' (sq_nonneg _)
    _ = ((M : ℝ) * a / 2) * ((t : ℝ) + 1) := by rw [← mul_assoc, hcM]
    _ ≤ ((M : ℝ) * a / 2) * (2 * (t : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by push_cast; ring

private theorem eventual_length_large (M : ℕ) (hM : 0 < M) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℕ => ((M * t : ℕ) : ℝ) * c) atTop atTop := by
  have hnat : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hMc : 0 < (M : ℝ) * c := mul_pos (Nat.cast_pos.mpr hM) hc
  simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
    (tendsto_const_mul_atTop_of_pos hMc).mpr hnat

/-- Finite hash inequalities at all sufficiently large primes give every required
finite lower-rate certificate. The scale relation is the exact entropy exponent
appearing in the collision estimate. -/
theorem lowerRates_of_hash_certificate {n : ℕ} (d : Fin n → ℕ)
    (hk : 3 ≤ modeCount d) (β : ℝ) (hβ : 0 ≤ β)
    (hscale : ((modeCount d - 2 : ℕ) : ℝ) * β =
      Real.log (Fintype.card (DickeSupport d) : ℝ) - entropy d)
    (K P : ℕ)
    (hfinite : ∀ p : ℕ, ∀ [Fact p.Prime], P < p → ∀ t : ℕ, 0 < t →
      ∀ δ : ℝ, 0 < δ → ∀ B : Finset (ZMod p), FieldAverageFree (modeCount d - 1) B →
      (let N := Fintype.card (DickeSupport d) * t
       (N : ℝ) * (β + δ) ≤ Real.log (p : ℝ) →
       (1 - (K : ℝ) * Real.exp (-(N : ℝ) * δ)) *
           ((balancedSet (DickeSupport d) t).card : ℝ) * (B.card : ℝ) ≤
         (subrank d N : ℝ) * (p : ℝ) ^ (modeCount d - 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ entropy d - ε ≤ logRate d N := by
  intro ε hε
  let M := Fintype.card (DickeSupport d)
  let R : ℝ := ((modeCount d - 2 : ℕ) : ℝ)
  let L := modeCount d - 1
  have hM : 0 < M := Fintype.card_pos
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRL : (L : ℝ) = R + 1 := by
    have he : L = (modeCount d - 2) + 1 := by dsimp [L]; omega
    simp [he, R]
  let δ := min 1 (ε / (4 * (R + β + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hd : δ * (R + β + 1) ≤ ε / 4 := by
    have hden : 0 < 4 * (R + β + 1) := by positivity
    have h := (le_div_iff₀ hden).mp (show δ ≤ ε / (4 * (R + β + 1)) from min_le_right _ _)
    linarith
  have hquad : (R + δ) * (β + δ) ≤ R * β + ε / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hδ.le]
  let C := (R + δ) * Real.log 4 + Real.log 2
  obtain ⟨T, hT⟩ := exists_large_fieldAverageFree L hL δ hδ
  let U := max (max P T) (2 * K)
  have hbig : ∀ᶠ t : ℕ in atTop, (U : ℝ) < Real.exp (((M * t : ℕ) : ℝ) * δ) :=
    (Real.tendsto_exp_atTop.comp (eventual_length_large M hM δ hδ)).eventually_gt_atTop _
  have hconstant : ∀ᶠ t : ℕ in atTop, C < ((M * t : ℕ) : ℝ) * (ε / 4) :=
    (eventual_length_large M hM (ε / 4) (by positivity)).eventually_gt_atTop _
  have hselect := (eventually_gt_atTop (0 : ℕ)).and
    (hbig.and (hconstant.and (eventually_log_loss M hM (ε / 4) (by positivity))))
  obtain ⟨t, ht, hbig, hconstant, hpoly⟩ := hselect.exists
  let N := M * t
  have hN : 0 < N := Nat.mul_pos hM ht
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let x := (N : ℝ) * (β + δ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  obtain ⟨p, hp, hplower, hpupper⟩ := prime_log_window x hx
  let _ : Fact p.Prime := ⟨hp⟩
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hxb : (N : ℝ) * δ ≤ x := by
    dsimp [x]
    exact mul_le_mul_of_nonneg_left (by linarith) hN'.le
  have hUp : U < p := Nat.cast_lt.mp (hbig.trans_le ((Real.exp_le_exp.mpr hxb).trans hplower.le))
  have hPp : P < p := ((le_max_left P T).trans (le_max_left (max P T) (2 * K))).trans_lt hUp
  have hTp : T ≤ p := ((le_max_right P T).trans (le_max_left (max P T) (2 * K))).trans hUp.le
  obtain ⟨B, hBfree, hB, hBlog⟩ := hT p hTp
  have hpmin := (Real.log_le_log (Real.exp_pos x) hplower.le)
  rw [Real.log_exp] at hpmin
  have hfin := hfinite p hPp t ht δ hδ B hBfree hpmin
  have hk2 : (2 : ℝ) * (K : ℝ) ≤ Real.exp ((N : ℝ) * δ) := by
    have hKU : (2 : ℝ) * (K : ℝ) ≤ (U : ℝ) := by
      exact_mod_cast (le_max_right (max P T) (2 * K))
    exact hKU.trans hbig.le
  have hfactor : 1 / 2 ≤ 1 - (K : ℝ) * Real.exp (-(N : ℝ) * δ) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    have h := (div_le_iff₀ (Real.exp_pos ((N : ℝ) * δ))).mpr
      (show (K : ℝ) ≤ (1 / 2) * Real.exp ((N : ℝ) * δ) by linarith)
    linarith
  obtain ⟨hA, hAlog⟩ := balanced_log_card (Ω := DickeSupport d) hM t
  have hA' : 0 < ((balancedSet (DickeSupport d) t).card : ℝ) := Nat.cast_pos.mpr hA
  have hB' : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB
  have hQ' : 0 < (subrank d N : ℝ) := Nat.cast_pos.mpr (subrank_pos d (by omega) N)
  have hhalf : ((1 / 2 : ℝ) * ((balancedSet (DickeSupport d) t).card : ℝ)) *
      (B.card : ℝ) ≤ (subrank d N : ℝ) * (p : ℝ) ^ L := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hA'.le) hB'.le).trans hfin
  have hhalfLog := Real.log_le_log (by positivity : 0 <
    ((1 / 2 : ℝ) * ((balancedSet (DickeSupport d) t).card : ℝ)) * (B.card : ℝ)) hhalf
  rw [Real.log_mul (by positivity) hB'.ne', Real.log_mul (by norm_num) hA'.ne',
    Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
    Real.log_mul hQ'.ne' (pow_ne_zero _ hp'.ne'), Real.log_pow, hRL] at hhalfLog
  have hmain : (N : ℝ) * Real.log (M : ℝ) -
      (M : ℝ) ^ 2 * Real.log ((t : ℝ) + 1) -
      (R + δ) * Real.log (p : ℝ) - Real.log 2 ≤ Real.log (subrank d N : ℝ) := by
    linarith [hAlog, hBlog]
  have hpLoss : (R + δ) * Real.log (p : ℝ) ≤
      (N : ℝ) * (Real.log (M : ℝ) - entropy d + ε / 4) + (R + δ) * Real.log 4 := by
    calc
      _ ≤ (R + δ) * (x + Real.log 4) := mul_le_mul_of_nonneg_left hpupper (by positivity)
      _ = (N : ℝ) * ((R + δ) * (β + δ)) + (R + δ) * Real.log 4 := by dsimp [x]; ring
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        apply mul_le_mul_of_nonneg_left _ hN'.le
        exact hquad.trans_eq (congrArg (fun z : ℝ => z + ε / 4) hscale)
  refine ⟨N, hN, ?_⟩
  unfold logRate
  apply (le_div_iff₀ hN').mpr
  change C < (N : ℝ) * (ε / 4) at hconstant
  change (M : ℝ) ^ 2 * Real.log ((t : ℝ) + 1) ≤ (N : ℝ) * (ε / 4) at hpoly
  dsimp [C] at hconstant
  have hnonneg := mul_nonneg hN'.le hε.le
  linarith

end NLA.TR28

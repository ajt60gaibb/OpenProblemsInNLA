import NLA.TR28.AverageFree
import NLA.TR28.Hash

/-! Large finite-field average-free sets at every sufficiently large prime. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

private theorem cast_eq_cast_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h

private theorem cast_averageFree {L p m : ℕ} [Fact p.Prime] {B : Finset ℕ}
    (hL : 0 < L) (hf : AverageFree L B) (hcap : L * m ≤ p) (hB : ∀ a ∈ B, a < m) :
    FieldAverageFree L (B.image (Nat.cast : ℕ → ZMod p)) ∧
      (B.image (Nat.cast : ℕ → ZMod p)).card = B.card := by
  classical
  have hmp : m ≤ p := (Nat.le_mul_of_pos_left _ hL).trans hcap
  constructor
  · intro x y hx hy hmean
    choose a ha hax using fun i => Finset.mem_image.mp (hx i)
    obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hy
    have hcast : (((∑ i, a i) : ℕ) : ZMod p) = ((L * b : ℕ) : ZMod p) := by
      push_cast
      simpa only [hax, hby] using hmean
    have hsumlt : (∑ i, a i) < p := by
      calc
        _ < ∑ _ : Fin L, m := by
          apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          exact fun i _ => hB _ (ha i)
        _ = L * m := by simp
        _ ≤ _ := hcap
    have hblt : L * b < p := (Nat.mul_lt_mul_of_pos_left (hB b hb) hL).trans_le hcap
    have he := hf a b ha hb (cast_eq_cast_of_lt hsumlt hblt hcast)
    intro i
    rw [← hax i, ← hby, he i]
  · apply Finset.card_image_iff.mpr
    intro a ha b hb
    exact cast_eq_cast_of_lt ((hB a ha).trans_le hmp) ((hB b hb).trans_le hmp)

private theorem exists_base {L D p : ℕ} (hL : 2 ≤ L) (hD : 1 ≤ D) (hp : L * (L * 2) ^ D ≤ p) :
    ∃ m : ℕ, 2 ≤ m ∧ L * (L * m) ^ D ≤ p ∧ p < L * (L * (m + 1)) ^ D := by
  let S : Set ℕ := {m | L * (L * m) ^ D ≤ p}
  have hne : S.Nonempty := ⟨2, hp⟩
  have hmax : BddAbove S := by
    refine ⟨p, fun m hm => ?_⟩
    by_cases hz : m = 0
    · simp [hz]
    have hLm : 0 < L * m := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hz)
    calc
      m ≤ L * m := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (L * m) ^ D := by
        simpa using (pow_le_pow_right' (show 1 ≤ L * m by omega) hD)
      _ ≤ L * (L * m) ^ D := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ p := hm
  let m := sSup S
  have hm : m ∈ S := Nat.sSup_mem hne hmax
  have h2 : 2 ≤ m := le_csSup hmax (show 2 ∈ S from hp)
  refine ⟨m, h2, hm, ?_⟩
  by_contra! h
  have hh := le_csSup hmax (show m + 1 ∈ S from h)
  omega

private theorem sphere_log_bound {D m b : ℕ} (hm : 2 ≤ m)
    (hsize : m ^ D ≤ (D * m ^ 2 + 1) * b) :
    0 < b ∧ ((D : ℝ) - 2) * Real.log (m : ℝ) - Real.log ((D : ℝ) + 1) ≤
      Real.log (b : ℝ) := by
  have hb : 0 < b := by
    by_contra! h
    have hb : b = 0 := by omega
    have ht := Nat.pow_pos (show 0 < m by omega) (n := D)
    simp [hb] at hsize
    omega
  refine ⟨hb, ?_⟩
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hD' : 0 < (D : ℝ) + 1 := by positivity
  have hs₁ : (m : ℝ) ^ D ≤ ((D : ℝ) * (m : ℝ) ^ 2 + 1) * (b : ℝ) := by
    exact_mod_cast hsize
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm2 : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hs₂ : ((D : ℝ) * (m : ℝ) ^ 2 + 1) * (b : ℝ) ≤
      (((D : ℝ) + 1) * (m : ℝ) ^ 2) * (b : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ hb'.le
    linarith
  have hl := Real.log_le_log (pow_pos hm' _) (hs₁.trans hs₂)
  rw [Real.log_pow, Real.log_mul (mul_ne_zero hD'.ne' (pow_ne_zero _ hm'.ne')) hb'.ne',
    Real.log_mul hD'.ne' (pow_ne_zero _ hm'.ne'), Real.log_pow] at hl
  norm_num at hl
  linarith

/-- The loss from the near-field-size average-free set can be any fixed positive exponent. -/
theorem exists_large_fieldAverageFree (L : ℕ) (hL : 2 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ threshold : ℕ, ∀ p : ℕ, threshold ≤ p → ∀ [Fact p.Prime],
      ∃ B : Finset (ZMod p), FieldAverageFree L B ∧ 0 < B.card ∧
        (1 - ε) * Real.log (p : ℝ) ≤ Real.log (B.card : ℝ) := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (2 / ε)
  let D := D₀ + 3
  have hD : 3 ≤ D := by dsimp [D]; omega
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hεD : 2 / (D : ℝ) < ε := by
    apply (div_lt_iff₀ hD').mpr
    have h₀ := (div_lt_iff₀ hε).mp hD₀
    have h₁ : (D₀ : ℝ) * ε ≤ (D : ℝ) * ε := by
      apply mul_le_mul_of_nonneg_right _ hε.le
      exact_mod_cast (show D₀ ≤ D by dsimp [D]; omega)
    nlinarith
  let c : ℝ := 1 - 2 / (D : ℝ)
  have hc : 0 ≤ c := by
    have h₂ : (2 : ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
    exact sub_nonneg.mpr ((div_le_iff₀ hD').mpr (by simpa using h₂))
  let C : ℝ := (L : ℝ) * ((2 : ℝ) * (L : ℝ)) ^ D
  let bnd : ℝ := c * Real.log C + Real.log ((D : ℝ) + 1)
  have hgap : 0 < ε - 2 / (D : ℝ) := sub_pos.mpr hεD
  obtain ⟨T, hT⟩ := exists_nat_gt (Real.exp (bnd / (ε - 2 / (D : ℝ))))
  use max T (L * (L * 2) ^ D)
  intro p hp _
  have hpc : L * (L * 2) ^ D ≤ p := (le_max_right _ _).trans hp
  have hplog : bnd ≤ (ε - 2 / (D : ℝ)) * Real.log (p : ℝ) := by
    have hpp : Real.exp (bnd / (ε - 2 / (D : ℝ))) < (p : ℝ) :=
      hT.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hp))
    have hl := Real.log_lt_log (Real.exp_pos _) hpp
    rw [Real.log_exp] at hl
    have := (div_lt_iff₀ hgap).mp hl
    linarith
  obtain ⟨m, hm, hcap, hnext⟩ := exists_base hL (by omega) hpc
  obtain ⟨B, hB, hrange, hsize⟩ := exists_averageFree_sphere (D := D) hL hm
  obtain ⟨hfield, hcard⟩ := cast_averageFree (p := p) (by omega) hB hcap hrange
  refine ⟨B.image (Nat.cast : ℕ → ZMod p), hfield, ?_, ?_⟩
  · rw [hcard]
    exact (sphere_log_bound hm hsize).1
  · rw [hcard]
    have hq : (p : ℝ) < C * (m : ℝ) ^ D := by
      calc
        _ < (L : ℝ) * ((L : ℝ) * ((m : ℝ) + 1)) ^ D := by exact_mod_cast hnext
        _ ≤ C * (m : ℝ) ^ D := by
          have h := mul_le_mul_of_nonneg_left
            (show (m : ℝ) + 1 ≤ 2 * (m : ℝ) by
              have ht : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
              linarith) (show 0 ≤ (L : ℝ) by positivity)
          dsimp [C]
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by simpa [mul_assoc, mul_left_comm, mul_comm] using h) _)
            (by positivity)
    have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hC : 0 < C := by
      dsimp [C]
      have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hl := Real.log_le_log hp' hq.le
    rw [Real.log_mul hC.ne' (pow_ne_zero _ hm'.ne'), Real.log_pow] at hl
    have hlog := mul_le_mul_of_nonneg_left hl hc
    have hcs : c * (D : ℝ) = (D : ℝ) - 2 := by
      dsimp [c]
      rw [sub_mul, div_mul_cancel₀ _ hD'.ne', one_mul]
    rw [mul_add, ← mul_assoc, hcs] at hlog
    have hsizeLog := (sphere_log_bound hm hsize).2
    dsimp [bnd] at hplog
    have hrel : c - (1 - ε) = ε - 2 / (D : ℝ) := by dsimp [c]; ring
    rw [← hrel, sub_mul] at hplog
    linarith

end NLA.TR28

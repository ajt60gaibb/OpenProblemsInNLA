import Lee.BandCollect
import Lee.BandMasks

/-!
Assembly of the spectral localization theorem. The same coordinates and
scalar windows serve all three traces. The prescribed bandwidth absorbs
the error from the doubled block.
-/
set_option autoImplicit false
noncomputable section

namespace Lee.Cert
open Lee.Cost

private theorem bandwidth_error {m : ℕ} {e : ℝ} (hm : 2 ≤ m)
    (he : 0 < e) (he' : e < 1) :
    32 * (400 / (bandwidth m e:ℝ)^2) ≤ nu m e / 2 := by
  have hn := nu_pos hm he
  have hh : 0 < (bandwidth m e:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1000)
    (bandwidth_lower hm he he')
  have h₀ : 200 / Real.sqrt (nu m e) ≤ (bandwidth m e : ℝ) := Nat.le_ceil _
  have h₁ := (div_le_iff₀ (Real.sqrt_pos.mpr hn)).mp h₀
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  rw [mul_pow, Real.sq_sqrt hn.le] at h₂
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- The positive trace estimate alone suffices. Negating the matrix and
transporting by a permutation gives the negative and doubled estimates. -/
theorem bands_of_pos {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (hpos : ∀ (n l : ℕ) {ε : ℝ}, 0 ≤ ε → PosBand (Fin n) l p ε) :
    Bands m p := by
  intro e he he' x
  have hh := bandwidth_lower hm he he'
  obtain ⟨z,t,ht,htx,htb,h1,h2,h3⟩ := rotate_band hp m x
  obtain ⟨l,φ,d,hφ2,hφ,hd,hs,hbudget,herr⟩ := band_masks hp hp' _ hh t ht
  have hneg (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {ι : Type} [Fintype ι] [DecidableEq ι] :
      NegBand ι k p ε := pos_to_neg (fun n => hpos n k hε)
  obtain ⟨y,hyr,hyc,hyt⟩ :=
    collect_band hm hp hp' hpos (fun k {_} hε {_} _ _ => hneg k hε)
      _ hh z t ht h1 h2 h3 φ d hφ2 hφ hd hs herr
  refine ⟨l,y,d,hyr,?_,?_⟩
  · rw [← htb]
    simp only [hyc]
    exact hbudget
  · have hs0 : 0 ≤ ∑ i, t i ^ p := Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (ht _) _
    have hk := mul_le_mul_of_nonneg_right (bandwidth_error hm he he') hs0
    rw [← htx, ← htb]
    exact ⟨hyt.1.trans hk, hyt.2.1.trans hk, hyt.2.2.trans hk⟩

end Lee.Cert

import Lee.BandCompress
import Lee.BandDoubled
import Lee.BandReindex

/-! Simultaneous compression of the three trace coordinates. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace Lee.Cert
open Matrix Lee.Block NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem combine_band_error {m : ℕ} {p a b e : ℝ} (hm : 2 ≤ m)
    (hp : 1 < p) (ha : |a| ≤ 4 * e) (hb : |b| ≤ 4 * e) :
    |((m:ℝ)-1) ^ (1-p) * a - b| ≤ 32 * e := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : 0 ≤ ((m:ℝ)-1) ^ (1-p) := Real.rpow_nonneg (by linarith) _
  have h₁ : ((m:ℝ)-1) ^ (1-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith) (by linarith)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h₀]
  have hc := mul_le_of_le_one_left (abs_nonneg a) h₁
  linarith [abs_nonneg a]

/-- Every window is compressed on its active coordinates, using the same
weights for the numerator, denominator and spectral constraint. -/
theorem collect_band {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (hpos : ∀ (n l : ℕ) {ε : ℝ}, 0 ≤ ε → PosBand (Fin n) l p ε)
    (hneg : ∀ (l : ℕ) {ε : ℝ}, 0 ≤ ε → ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
      NegBand ι l p ε)
    (h : ℕ) (_hh : (1000:ℝ) ≤ h) (x : Input) (t : Fin x.n → ℝ)
    (ht : ∀ i, 0 ≤ t i) (h1 : x.Q ≤ diagonal (fun i => (t i:ℂ)))
    (h2 : -x.Q ≤ diagonal (fun i => (t i:ℂ))) (h3 : x.Z ≤ diagonal (fun i => (t i:ℂ)))
    {l : ℕ} (φ : Fin l → Fin x.n → ℝ) (d : Fin l → ℝ)
    (hφ2 : ∀ b, ∑ i, φ i b ^ 2 = 1) (hφ : ∀ i b, 0 ≤ φ i b ∧ φ i b ≤ 1)
    (hd : ∀ i, 0 < d i) (hs : ∀ i b, φ i b ≠ 0 → t b ≤ d i)
    (herr : ∀ b c, 0 < t c → t c ≤ t b →
      (1-∑ i, φ i b * φ i c)^2 * t c ≤ (400 / (h:ℝ)^2)^2 * t b) :
    ∃ y : Fin l → Input, (∀ i, (y i).radius (d i)) ∧
      (∀ i, (y i).n = (Finset.univ.filter (fun b => φ i b ≠ 0 ∧ 0 < t b)).card) ∧
      (x.triple m p).Close (totals (fun i => (y i).triple m p))
        (32 * (400 / (h:ℝ)^2) * (∑ i, t i ^ p)) := by
  let ε := 400 / (h:ℝ)^2
  have he : 0 ≤ ε := by unfold ε; positivity
  have hφ0 (i b) := (hφ i b).1
  have h4 : -x.Z ≤ diagonal (fun i => (t i:ℂ)) :=
    (neg_nonpos.mpr x.hZ.nonneg).trans (x.hZ.nonneg.trans h3)
  have hc (i) := compress_band hp m x t (φ i) (d i) (hd i) ht (hφ i) (hs i) h1 h2 h3
  choose y hyr hyc hyt using hc
  refine ⟨y,hyr,hyc,?_⟩
  have hs0 : 0 ≤ ∑ i, t i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ht _) _
  have hz0 := compress_pos_trace (zero_lt_one.trans hp) x.hZ
  simp only [Triple.Close, totals, hyt]
  dsimp only [Input.triple]
  rw [hz0]
  have hb := band_blocks hp hp' he ht h1 h2 h3 x.hZ x.hQ hφ0 hφ2 herr
    (fun {_} _ _ => hneg l he)
  have ha := hpos x.n l he (ψ := φ) ht h3 h4 x.hZ.isHermitian hφ0 hφ2 herr
  have hc := hpos x.n l he (ψ := φ) ht h1 h2 x.hQ hφ0 hφ2 herr
  have hd' := hneg l he (ψ := φ) ht h1 h2 x.hQ hφ0 hφ2 herr
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 32) he) hs0), hb, ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sub_sub_sub_comm, ← mul_sub]
  rw [mul_assoc (32:ℝ)]
  rw [mul_assoc (4:ℝ)] at hc hd'
  exact combine_band_error hm hp hc hd'

end Lee.Cert

import Lee.BandDual

/-! Localizing a positive trace power using dual pairs of partition weights. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert.Band
open NLA.MI20 NLA.MI20.Internal Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n l : ℕ} {A B D W : Matrix (Fin n) (Fin n) ℂ} {p q : ℝ}
    {φ : Fin l → Fin n → ℝ}

def window (p : ℝ) (u : Fin n → ℝ) := diagR (fun j => (u j)^(1/p))

theorem window_psd {u : Fin n → ℝ} (p : ℝ) (h : ∀ i, 0 ≤ u i) :
    (window p u).PosSemidef := diag_nonneg fun i => Real.rpow_nonneg (h i) _

theorem window_power {u : Fin n → ℝ} (h : ∀ i, 0 ≤ u i) (hp : 0 < p) :
    window p u ^ (2*p) = diagR (fun i => (u i)^2) := by
  unfold window
  rw [diag_pow (fun i => Real.rpow_nonneg (h i) _)]
  congr 1
  funext i
  rw [← Real.rpow_mul (h i), show 1/p * (2*p) = (2:ℝ) by field_simp, Real.rpow_two]

theorem window_pair {u : Fin n → ℝ} (h : ∀ i, 0 ≤ u i) (hpq : p.HolderConjugate q) :
    window p u * window q u = diagR u := by
  unfold window diagR
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, one_div, one_div, ← Real.rpow_add_of_nonneg (h i)
    (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
    (Real.holderConjugate_iff.mp hpq).2, Real.rpow_one]

theorem window_sum (h : ∀ i j, 0 ≤ φ i j) (hn : ∀ j, ∑ i, (φ i j)^2 = 1)
    (hp : 0 < p) : ∑ i, window p (φ i) ^ (2*p) = 1 := by
  ext j k
  rw [Matrix.sum_apply]
  simp_rw [fun i => window_power (h i) hp]
  by_cases hj : j = k
  · subst k
    simp only [diagR, diagonal_apply_eq, one_apply_eq, ← Complex.ofReal_sum, hn, Complex.ofReal_one]
  · simp [diagR, hj]

theorem sand_psd (hw : W.PosSemidef) (ha : A.PosSemidef) : (W*A*W).PosSemidef := by
  simpa only [hw.isHermitian.eq] using ha.mul_mul_conjTranspose_same W

theorem sand_herm (hw : W.PosSemidef) (ha : A.IsHermitian) : (W*A*W).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hw.isHermitian.eq, ha.eq, Matrix.mul_assoc]

theorem sand_mono (hw : W.PosSemidef) (h : A ≤ B) : W*A*W ≤ W*B*W := by
  have hh := (sand_psd hw (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))).nonneg
  rwa [Matrix.mul_sub, Matrix.sub_mul, sub_nonneg] at hh

theorem window_contract (h : ∀ i j, 0 ≤ φ i j) (hn : ∀ j, ∑ i, (φ i j)^2 = 1)
    (hp : 1 < p) (ha : A.PosSemidef) :
    (∑ i, ((window p (φ i) * A * window p (φ i)) ^ p).trace.re) ≤ (A ^ p).trace.re := by
  have hb (i : Fin l) := alt hp (window_psd p (h i)) ha
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  simp_rw [← ALT.trace_pow (sand_psd (window_psd p (h _)) ha)] at hh
  refine hh.trans_eq ?_
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    window_sum h hn (zero_lt_one.trans hp), Matrix.one_mul]

theorem window_upper (h : ∀ i j, 0 ≤ φ i j) (hn : ∀ j, ∑ i, (φ i j)^2 = 1)
    (hp : 1 < p) (hb : B.IsHermitian) :
    (∑ i, posTrace p (window p (φ i) * B * window p (φ i))) ≤ posTrace p B := by
  obtain ⟨P,hP,hBP,hτ,_⟩ := positive_part hb hp
  refine le_trans ?_ ((window_contract h hn hp hP).trans_eq hτ)
  apply Finset.sum_le_sum
  intro i _
  have hw := window_psd p (h i)
  have hc := sand_psd hw hP
  rw [← norm_pow hc (zero_lt_one.trans hp), ← pos_norm hc (zero_lt_one.trans hp)]
  exact pos_mono (sand_herm hw hb) hc.isHermitian (sand_mono hw hBP) hp

theorem window_cyclic {u : Fin n → ℝ} (h : ∀ i, 0 ≤ u i) (hpq : p.HolderConjugate q)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ((window q u * A * window q u) * (window p u * B * window p u)).trace =
      (A * (diagR u * B * diagR u)).trace := by
  have he : (window q u * A * window q u) * (window p u * B * window p u) =
      window q u * ((A * ((window q u * window p u) * B)) * window p u) := by
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.trace_mul_comm (window q u), Matrix.mul_assoc _ (window p u), window_pair h hpq,
    window_pair h hpq.symm, Matrix.mul_assoc A]

theorem window_lower (h : ∀ i j, 0 ≤ φ i j) (hn : ∀ j, ∑ i, (φ i j)^2 = 1)
    (hp : 1 < p) (hb : B.IsHermitian) (ha : A.PosSemidef) :
    p * (A * (∑ i, diagR (φ i) * B * diagR (φ i))).trace.re ≤
      (∑ i, posTrace p (window p (φ i) * B * window p (φ i))) +
        (p-1) * (A ^ (p/(p-1))).trace.re := by
  let q := p/(p-1)
  have hc : p.HolderConjugate q := conjugate hp
  have hs (i : Fin l) := dual (sand_psd (window_psd q (h i)) ha)
    (sand_herm (window_psd p (h i)) hb) hp
  have hs' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
  simp_rw [fun i => window_cyclic (h i) hc A B] at hs'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum] at hs'
  exact hs'.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (window_contract h hn hc.symm.lt ha) (sub_pos.mpr hp).le) _)

end Lee.Cert.Band

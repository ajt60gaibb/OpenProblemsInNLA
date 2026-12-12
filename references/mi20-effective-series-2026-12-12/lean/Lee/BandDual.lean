import Lee.BandALT
import Lee.Localize

/-! Convex duality for the positive trace power, including singular matrices. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert.Band
open NLA.MI20 NLA.MI20.Internal Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def diagR (t : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (t i : ℂ)
omit [Fintype ι] in
theorem diag_nonneg {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) : (diagR t).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro i
  exact_mod_cast ht i

variable {n : ℕ} {A B D : Matrix (Fin n) (Fin n) ℂ} {p q : ℝ}

theorem diag_pow {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (r : ℝ) :
    diagR t ^ r = diagR (fun i => (t i) ^ r) := by
  let h := (diag_nonneg ht).isHermitian
  let U := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have he : diagR t * U = U * diagR h.eigenvalues := by
    have hh : U * diagR h.eigenvalues * star U = diagR t := spectralFun_id h
    conv_lhs => rw [← hh]
    rw [Matrix.mul_assoc, show star U * U = 1 from Unitary.coe_star_mul_self h.eigenvectorUnitary, Matrix.mul_one]
  have hg : diagR (fun i => t i ^ r) * U = U * diagR (fun i => h.eigenvalues i ^ r) := by
    ext i j
    have hh := congrFun (congrFun he i) j
    simp only [diagR, diagonal_mul, mul_diagonal] at hh ⊢
    by_cases hz : U i j = 0
    · simp [hz]
    rw [mul_comm] at hh ⊢
    have h' : t i = h.eigenvalues j := Complex.ofReal_injective (mul_left_cancel₀ hz hh)
    rw [h']
    rfl
  rw [ALT.pow_eq (diag_nonneg ht)]
  change U * diagR (fun i => h.eigenvalues i ^ r) * star U = _
  rw [← hg, Matrix.mul_assoc, show U * star U = 1 from Unitary.coe_mul_star_self h.eigenvectorUnitary,
    Matrix.mul_one]

theorem norm_pow (ha : A.PosSemidef) (hp : 0 < p) :
    schattenNorm p A ^ p = (A ^ p).trace.re := by
  have hn : 0 ≤ ∑ i, ha.isHermitian.eigenvalues i ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha.eigenvalues_nonneg i) _
  rw [ALT.trace_pow ha, spectralSum_eq _ ha.isHermitian, schattenNorm_posSemidef ha, one_div,
    Real.rpow_inv_rpow hn hp.ne']

theorem trace_diag {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (r : ℝ) :
    ((diagR t)^r).trace.re = ∑ i, t i ^ r := by
  rw [diag_pow ht]
  simp [diagR, trace_diagonal, Complex.re_sum]

theorem pos_norm (ha : A.PosSemidef) (hp : 0 < p) :
    posTrace p A = schattenNorm p A ^ p := by
  rw [posTrace, spectralSum_eq _ ha.isHermitian, norm_pow ha hp, ALT.trace_pow ha,
      spectralSum_eq _ ha.isHermitian]
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (ha.eigenvalues_nonneg i)]

theorem positive_part (hb : B.IsHermitian) (hp : 1 < p) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosSemidef ∧ B ≤ P ∧
      (P^p).trace.re = posTrace p B ∧ ((P^(p-1)) * B).trace.re = posTrace p B := by
  let g : ℝ → ℝ := fun x => max x 0
  let P := cfc g B
  have hP : P.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg (fun _ _ => le_max_right _ _))
  have hg : Continuous g := continuous_id.max continuous_const
  have hr (r : ℝ) (hr : 0 < r) : P ^ r =
      spectralFun hb (fun x => ((g x ^ r : ℝ) : ℂ)) := by
    rw [CFC.rpow_eq_cfc_real hP.nonneg]
    unfold P
    rw [← cfc_comp (fun x : ℝ => x ^ r) g B hb.isSelfAdjoint
      ((continuous_id.rpow_const (fun _ => Or.inr hr.le)).continuousOn)
      hg.continuousOn, hb.cfc_eq]
    rfl
  refine ⟨P,hP,?_,?_,?_⟩
  · have hh : cfc (id : ℝ → ℝ) B ≤ cfc g B :=
      cfc_mono (fun _ _ => le_max_left _ _) continuous_id.continuousOn hg.continuousOn
    rwa [cfc_id ℝ B hb.isSelfAdjoint] at hh
  · rw [hr p (zero_lt_one.trans hp), trace_spectralFun, Complex.re_sum, posTrace,
      spectralSum_eq _ hb]
    rfl
  · rw [hr _ (sub_pos.mpr hp)]
    conv_lhs => arg 1; arg 1; arg 2; rw [← spectralFun_id hb]
    rw [spectralFun_mul, trace_spectralFun, Complex.re_sum, posTrace, spectralSum_eq _ hb]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, ← Complex.ofReal_mul, Complex.ofReal_re]
    rcases le_total 0 (hb.eigenvalues i) with hi|hi
    · rw [max_eq_left hi]
      have h := Real.rpow_add_of_nonneg hi (sub_nonneg.mpr hp.le) (show (0:ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one, sub_add_cancel] at h
      exact h.symm
    · rw [max_eq_right hi, Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul,
        Real.zero_rpow (zero_lt_one.trans hp).ne']

theorem psd_mono (ha : A.PosSemidef) (h : B ≤ D) :
    (A * B).trace.re ≤ (A * D).trace.re := by
  have hh := trace_mul_posSemidef_re_nonneg ha
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  rwa [Matrix.mul_sub, trace_sub, Complex.sub_re, sub_nonneg] at hh

theorem holder (ha : A.PosSemidef) (hb : B.PosSemidef) (hpq : p.HolderConjugate q) :
    (A * B).trace.re ≤ (A ^ p).trace.re / p + (B ^ q).trace.re / q := by
  have hh := (Complex.re_le_norm _).trans (NLA.MI20.norm_trace_mul_le_schattenHolder A B hpq.symm)
  have hy := hh.trans (Real.young_inequality_of_nonneg
    (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _) hpq)
  rwa [norm_pow ha hpq.pos, norm_pow hb hpq.symm.pos] at hy

theorem conjugate (hp : 1 < p) : p.HolderConjugate (p / (p-1)) := by
  rw [Real.holderConjugate_iff]
  have := sub_pos.mpr hp
  have := zero_lt_one.trans hp
  refine ⟨hp, ?_⟩
  field_simp
  ring

theorem dual (ha : A.PosSemidef) (hb : B.IsHermitian) (hp : 1 < p) :
    p * (A * B).trace.re ≤ posTrace p B + (p-1) * (A ^ (p/(p-1))).trace.re := by
  obtain ⟨P,hP,hBP,hp',_⟩ := positive_part hb hp
  have h := (psd_mono ha hBP).trans (holder ha hP (conjugate hp).symm)
  rw [hp', div_div_eq_mul_div, ← add_div, le_div_iff₀ (zero_lt_one.trans hp)] at h
  linarith

theorem gradient (hp : 1 < p) (ha : A.PosSemidef) :
    (A ^ (p-1)) ^ (p/(p-1)) = A ^ p := by
  rw [CFC.rpow_rpow_of_exponent_nonneg _ _ _ (sub_pos.mpr hp).le
    (conjugate hp).symm.pos.le ha.nonneg, mul_div_cancel₀ _ (sub_pos.mpr hp).ne']

theorem pos_mono (ha : A.IsHermitian) (hb : B.IsHermitian) (h : A ≤ B) (hp : 1 < p) :
    posTrace p A ≤ posTrace p B := by
  obtain ⟨P,hP,_,hτ,he⟩ := positive_part ha hp
  have hu : (P ^ (p-1)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hh := dual hu hb hp
  rw [gradient hp hP, hτ] at hh
  have h₁ := psd_mono hu h
  rw [he] at h₁
  linarith [mul_le_mul_of_nonneg_left h₁ (zero_lt_one.trans hp).le]

theorem grad_budget {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (hp : 1 < p) (hp' : p < 2)
    (ha : A.PosSemidef) (hs : (A ^ p).trace.re ≤ ∑ i, t i ^ p) :
    ((A ^ (p-1) * A ^ (p-1)) * diagR (fun i => t i ^ (2-p))).trace.re ≤ ∑ i, t i ^ p := by
  let a := (p-1)*2
  let b := 2-p
  have ha0 : 0 < a := by unfold a; linarith
  have hb0 : 0 < b := sub_pos.mpr hp'
  have hp0 := zero_lt_one.trans hp
  have hc : (p/a).HolderConjugate (p/b) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ ha0]; unfold a; linarith
    · rw [inv_div, inv_div, ← add_div, show a+b = p by unfold a b; ring, div_self hp0.ne']
  have hu : (A ^ a).PosSemidef := Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hv : (diagR t ^ b).PosSemidef := Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hh := holder hu hv hc
  rw [CFC.rpow_rpow_of_exponent_nonneg _ _ _ ha0.le hc.pos.le ha.nonneg,
    CFC.rpow_rpow_of_exponent_nonneg _ _ _ hb0.le hc.symm.pos.le (diag_nonneg ht).nonneg,
    mul_div_cancel₀ _ ha0.ne', mul_div_cancel₀ _ hb0.ne', trace_diag ht] at hh
  have hsq : A^(p-1) * A^(p-1) = A ^ a := by
    rw [ALT.pow_add ha (sub_pos.mpr hp) (sub_pos.mpr hp), ← mul_two]
  rw [hsq, ← diag_pow ht]
  apply hh.trans
  refine (add_le_add_left (div_le_div_of_nonneg_right hs hc.pos.le) _).trans_eq ?_
  rw [div_eq_mul_inv _ (p/a), div_eq_mul_inv _ (p/b), ← mul_add, (Real.holderConjugate_iff.mp hc).2, mul_one]

end Lee.Cert.Band

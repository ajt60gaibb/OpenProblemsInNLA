/-
MI-09: sharp Schatten triangle constants for the arithmetic symmetric modulus.

Main results (all in namespace `MI09`):
* `MI09_dimension_two`, `cSym_dimension_two`: the exact value of `c_p^sym(m,2)` for every real
  `1 ≤ p < ∞` and every `m ≥ 2`, as the maximum over `r ∈ [0,1]` of the explicit function `Phi p r`;
* `frobenius_dimension_two`, `cubic_unique`: for `p = 2` its square is the unique positive root of
  `x^3 + 16 x^2 - 8 x - 10`;
* `lower_bound_three`, `improves_published`: for every `n ≥ 3`, `m ≥ 2`, `p ≥ 1` a lower bound that
  improves the published one by the factor `(3/(2√2))^(1/p)`.

The informal proof is in SOLUTION.md.
-/
import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder

namespace MI09


/-- arithmetic symmetric modulus. -/
noncomputable def symMod {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ))

/-- Schatten norm -/
noncomputable def schatten {n : ℕ} (p : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (∑ i, (Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i)) ^ p) ^ (1 / p)

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def frob2 (X : M2) : ℝ := Complex.normSq (X 0 0) + Complex.normSq (X 0 1)
  + Complex.normSq (X 1 0) + Complex.normSq (X 1 1)

/-- the trace norm of a `2 × 2` matrix -/
noncomputable def tau (X : M2) : ℝ := Real.sqrt (frob2 X + 2 * ‖X.det‖)

lemma cayley (M : M2) : M * M = M.trace • M - M.det • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

lemma trace_frob (X : M2) : (Xᴴ * X).trace = (frob2 X : ℂ) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, frob2, Complex.normSq_eq_conj_mul_self]
  ring

lemma trace_frob' (X : M2) : (X * Xᴴ).trace = (frob2 X : ℂ) := by
  rw [Matrix.trace_mul_comm, trace_frob]

lemma frob2_nonneg (X : M2) : 0 ≤ frob2 X := by
  unfold frob2; have := Complex.normSq_nonneg; have a := this (X 0 0); have b := this (X 0 1)
  have c := this (X 1 0); have d := this (X 1 1); linarith

lemma tau_sq (X : M2) : tau X ^ 2 = frob2 X + 2 * ‖X.det‖ := by
  unfold tau; rw [Real.sq_sqrt]; have := frob2_nonneg X; positivity

lemma tau_nonneg (X : M2) : 0 ≤ tau X := Real.sqrt_nonneg _

lemma tau_pos {X : M2} (hX : X ≠ 0) : 0 < tau X := by
  unfold tau
  apply Real.sqrt_pos.mpr
  have hf : 0 < frob2 X := by
    by_contra h
    apply hX
    have h0 := le_antisymm (not_lt.mp h) (frob2_nonneg X)
    unfold frob2 at h0
    have := Complex.normSq_nonneg
    have a := this (X 0 0); have b := this (X 0 1); have c := this (X 1 0); have d := this (X 1 1)
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> rw [← Complex.normSq_eq_zero] <;> linarith
  positivity

lemma sqrt_aux (M : M2) (hM : M.PosSemidef) (t d : ℝ) (ht : 0 < t) (hd : 0 ≤ d)
    (hdet : M.det = (d : ℂ) ^ 2) (htr : M.trace + 2 * d = (t : ℂ) ^ 2) :
    CFC.sqrt M = ((t⁻¹ : ℝ) : ℂ) • (M + (d : ℂ) • (1 : M2)) := by
  have hpsd : (((t⁻¹ : ℝ) : ℂ) • (M + (d : ℂ) • (1 : M2))).PosSemidef := by
    apply Matrix.PosSemidef.smul _ (by exact_mod_cast (inv_nonneg.mpr ht.le))
    exact hM.add (Matrix.PosSemidef.one.smul (by exact_mod_cast hd))
  apply CFC.sqrt_unique _ hpsd.nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have : (M + (d : ℂ) • (1 : M2)) * (M + (d : ℂ) • (1 : M2)) = ((t : ℂ) ^ 2) • M := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, cayley, hdet, ← htr]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    ext i j; simp; ring
  rw [this, smul_smul]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have : ((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ 2 = 1 := by
    push_cast; field_simp
  rw [this, one_smul]

lemma det_conj (X : M2) : (Xᴴ * X).det = ((‖X.det‖ : ℝ) : ℂ) ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]; push_cast; rfl

lemma sqrt_left {X : M2} (hX : X ≠ 0) : CFC.sqrt (Xᴴ * X) =
    (((tau X)⁻¹ : ℝ) : ℂ) • (Xᴴ * X + ((‖X.det‖ : ℝ) : ℂ) • (1 : M2)) := by
  apply sqrt_aux _ (posSemidef_conjTranspose_mul_self X) _ _ (tau_pos hX) (norm_nonneg _) (det_conj X)
  rw [trace_frob]; have := tau_sq X; exact_mod_cast this.symm

lemma sqrt_right {X : M2} (hX : X ≠ 0) : CFC.sqrt (X * Xᴴ) =
    (((tau X)⁻¹ : ℝ) : ℂ) • (X * Xᴴ + ((‖X.det‖ : ℝ) : ℂ) • (1 : M2)) := by
  apply sqrt_aux _ (posSemidef_self_mul_conjTranspose X) _ _ (tau_pos hX) (norm_nonneg _)
  · rw [← det_conj, Matrix.det_mul, Matrix.det_mul, mul_comm]
  rw [trace_frob']; have := tau_sq X; exact_mod_cast this.symm

/-- explicit polar phase -/
lemma exists_phase (X : M2) (hX : X ≠ 0) : ∃ W : M2, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
    W * X = CFC.sqrt (Xᴴ * X) ∧ X * W = CFC.sqrt (X * Xᴴ) := by
  obtain ⟨e, he1, he2⟩ : ∃ e : ℂ, e * star e = 1 ∧ e * X.det = ((‖X.det‖ : ℝ) : ℂ) := by
    by_cases h : X.det = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · have hn : ((‖X.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
      have hs : X.det * star X.det = ((‖X.det‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      refine ⟨star X.det / ((‖X.det‖ : ℝ) : ℂ), ?_, ?_⟩
      · simp only [star_div₀, star_star]
        rw [show star ((‖X.det‖ : ℝ) : ℂ) = ((‖X.det‖ : ℝ) : ℂ) from Complex.conj_ofReal _,
          div_mul_div_comm, mul_comm (star X.det), hs]
        field_simp
      · rw [div_mul_eq_mul_div, mul_comm (star X.det), hs]; field_simp
  have ht := tau_pos hX
  set W : M2 := (((tau X)⁻¹ : ℝ) : ℂ) • (Xᴴ + e • X.adjugate) with hW
  have hWX : W * X = CFC.sqrt (Xᴴ * X) := by
    rw [sqrt_left hX, hW, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.adjugate_mul,
      smul_smul, he2]
  have hXW : X * W = CFC.sqrt (X * Xᴴ) := by
    rw [sqrt_right hX, hW, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_adjugate,
      smul_smul, he2]
  have key : Wᴴ * W = 1 := by
    have hts : (tau X : ℂ) ^ 2 = (frob2 X : ℂ) + 2 * ((‖X.det‖ : ℝ) : ℂ) := by
      exact_mod_cast tau_sq X
    have h1 : X * X.adjugate = X.det • 1 := Matrix.mul_adjugate X
    have h2 : (X.adjugate)ᴴ * Xᴴ = (star X.det) • 1 := by
      rw [← Matrix.conjTranspose_mul, h1]; simp [Matrix.conjTranspose_smul]
    have h3 : X * Xᴴ + (X.adjugate)ᴴ * X.adjugate = (frob2 X : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, frob2,
          Complex.normSq_eq_conj_mul_self] <;> ring
    have he3 : star e * star X.det = ((‖X.det‖ : ℝ) : ℂ) := by
      rw [← star_mul', he2]; exact Complex.conj_ofReal _
    have : Wᴴ * W = ((((tau X)⁻¹ : ℝ) : ℂ) ^ 2 * (tau X : ℂ) ^ 2) • 1 := by
      have hc : star (((tau X)⁻¹ : ℝ) : ℂ) = (((tau X)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [hW, Matrix.conjTranspose_smul, hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hts,
        Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, h1,
        h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, he2, he3,
        mul_comm (star e) e, he1, one_smul]
      have : X * Xᴴ + ((‖X.det‖ : ℝ) : ℂ) • (1 : M2) + (((‖X.det‖ : ℝ) : ℂ) • (1 : M2) +
          (X.adjugate)ᴴ * X.adjugate) = (frob2 X : ℂ) • 1 + (2 * ((‖X.det‖ : ℝ) : ℂ)) • (1 : M2) := by
        rw [← h3]; module
      rw [this, ← add_smul, smul_smul, pow_two]
    rw [this]
    have ht' : (tau X : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have : (((tau X)⁻¹ : ℝ) : ℂ) ^ 2 * (tau X : ℂ) ^ 2 = 1 := by push_cast; field_simp
    rw [this, one_smul]
  exact ⟨W, key, mul_eq_one_comm.mp key, hWX, hXW⟩



/-- The explicit one-variable profile. -/
noncomputable def Phi (p r : ℝ) : ℝ :=
  (1 + r ^ p) ^ (1 / 2 - 1 / p) * ((1 + r - r ^ p) ^ p + r ^ p) ^ (1 / p)
    / Real.sqrt (1 + 2 * r - r ^ p)

lemma rpow_le_self {p r : ℝ} (hp : 1 ≤ p) (h0 : 0 ≤ r) (h1 : r ≤ 1) : r ^ p ≤ r := by
  calc r ^ p ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' h0 h1 zero_le_one hp
    _ = r := Real.rpow_one r

lemma K_pos {p r : ℝ} (hp : 1 ≤ p) (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 < 1 + 2 * r - r ^ p := by
  have := rpow_le_self hp h0 h1; linarith

lemma continuousOn_Phi {p : ℝ} (hp : 1 ≤ p) : ContinuousOn (Phi p) (Set.Icc 0 1) := by
  have hp0 : 0 < p := by linarith
  have hr : Continuous fun r : ℝ => r ^ p := Real.continuous_rpow_const hp0.le
  unfold Phi
  apply ContinuousOn.div
  · apply ContinuousOn.mul
    · apply ContinuousOn.rpow_const (by fun_prop)
      intro r hr; left
      have := Real.rpow_nonneg hr.1 p; positivity
    · apply ContinuousOn.rpow_const
      · exact ((Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp0.le)).add hr).continuousOn
      · intro r hr; right; positivity
  · exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
  · intro r hr
    exact (Real.sqrt_pos.mpr (K_pos hp hr.1 hr.2)).ne'

lemma exists_max {p : ℝ} (hp : 1 ≤ p) : ∃ c, IsGreatest (Phi p '' Set.Icc 0 1) c := by
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuousOn_Phi hp)
  exact ⟨Phi p r, ⟨r, hr, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩

lemma exists_param {p P : ℝ} (hp : 1 ≤ p) (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, (1 - r ^ p) / (1 + 2 * r - r ^ p) = P := by
  have hp0 : 0 < p := by linarith
  have hr : Continuous fun r : ℝ => r ^ p := Real.continuous_rpow_const hp0.le
  have hc : ContinuousOn (fun r : ℝ => (1 - r ^ p) / (1 + 2 * r - r ^ p)) (Set.Icc 0 1) := by
    refine ContinuousOn.div (continuous_const.sub hr).continuousOn
      ((continuous_const.add (continuous_const.mul continuous_id)).sub hr).continuousOn ?_
    intro r hr; exact (K_pos hp hr.1 hr.2).ne'
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hivt := intermediate_value_Icc' h01 hc
  have hmem : P ∈ Set.Icc ((1 - (1 : ℝ) ^ p) / (1 + 2 * 1 - (1 : ℝ) ^ p))
      ((1 - (0 : ℝ) ^ p) / (1 + 2 * 0 - (0 : ℝ) ^ p)) := by
    rw [Real.one_rpow, Real.zero_rpow hp0.ne']; norm_num; exact ⟨h0, h1⟩
  exact hivt hmem

lemma holder_two {p r d0 d1 : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) (h0 : 0 ≤ d0) (h1 : 0 ≤ d1) :
    d0 + r ^ (p - 1) * d1 ≤ (d0 ^ p + d1 ^ p) ^ (1 / p) * (1 + r ^ p) ^ (1 - 1 / p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  · have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin 2))
      (f := ![d0, d1]) (g := ![1, r ^ (p - 1)]) hpq
      (by intro i _; fin_cases i <;> simp [h0, h1])
      (by intro i _; fin_cases i <;> simp [Real.rpow_nonneg hr])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have e1 : (r ^ (p - 1)) ^ (p / (p - 1)) = r ^ p := by
      rw [← Real.rpow_mul hr]; congr 1; field_simp [show p - 1 ≠ 0 by linarith]
    have e2 : 1 / (p / (p - 1)) = 1 - 1 / p := by
      field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
    rw [Real.one_rpow, e1, e2] at h
    linarith

lemma scalar_main {p c s0 s1 d0 d1 : ℝ} (hp : 1 ≤ p) (hc : ∀ r ∈ Set.Icc (0 : ℝ) 1, Phi p r ≤ c)
    (hs : s1 ≤ s0) (hs1 : 0 ≤ s1) (hT : 0 < s0 + s1) (h0 : 0 ≤ d0) (h1 : 0 ≤ d1)
    (H : ∀ y0 y1 : ℝ, 0 ≤ y0 → 0 ≤ y1 →
      Real.sqrt ((s0 + s1) * (y0 * ((s0 - s1) * y0 + 2 * s1 * y1))) ≤ y0 * d0 + y1 * d1) :
    (s0 ^ p + s1 ^ p) ^ (1 / p) ≤ c * (d0 ^ p + d1 ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set T := s0 + s1 with hTdef
  obtain ⟨r, hr, hP⟩ := exists_param (P := (s0 - s1) / T) hp
    (div_nonneg (by linarith) hT.le) ((div_le_one hT).mpr (by linarith))
  set u := r ^ p with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hr.1 p
  have hur : u ≤ r := rpow_le_self hp hr.1 hr.2
  set K := 1 + 2 * r - u with hK
  have hKpos : 0 < K := K_pos hp hr.1 hr.2
  have hs0' : s0 = T / K * (1 + r - u) := by
    rw [div_eq_div_iff hKpos.ne' hT.ne'] at hP
    field_simp
    have : (1 - u) * T = (s0 - s1) * K := hP
    rw [hK] at this ⊢
    have hh : s1 = T - s0 := by rw [hTdef]; ring
    rw [hh] at this; linarith
  have hs1' : s1 = T / K * r := by
    have hh : s1 = T - s0 := by rw [hTdef]; ring
    rw [hh, hs0']; field_simp; rw [hK]; ring
  have hrr : r ^ (p - 1) * r = u := by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, mul_zero, hu, ← h, Real.zero_rpow hp0.ne']
    · rw [hu, ← Real.rpow_add_one h.ne']; congr 1; ring
  have hy : 0 ≤ r ^ (p - 1) := Real.rpow_nonneg hr.1 _
  have hH := H 1 (r ^ (p - 1)) zero_le_one hy
  have hval : T * (1 * ((s0 - s1) * 1 + 2 * s1 * r ^ (p - 1))) = T ^ 2 * ((1 + u) / K) := by
    have : s0 - s1 = T / K * (1 - u) := by rw [hs0', hs1']; ring
    rw [this, show 2 * s1 * r ^ (p - 1) = T / K * (2 * u) by rw [hs1', ← hrr]; ring]
    ring
  rw [hval, Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT.le, Real.sqrt_div (by positivity)] at hH
  have hHo := holder_two hp hr.1 h0 h1
  set N := (d0 ^ p + d1 ^ p) ^ (1 / p) with hN
  have hNn : 0 ≤ N := Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg h1 _)) _
  have h3 : T * (Real.sqrt (1 + u) / Real.sqrt K) ≤ N * (1 + u) ^ (1 - 1 / p) := by linarith
  have hb : (0 : ℝ) < 1 + u := by linarith
  have hw : 0 ≤ 1 + r - u := by linarith
  set E := ((1 + r - u) ^ p + u) ^ (1 / p) with hE
  have hEn : 0 ≤ E := Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hw _) hu0) _
  have hL : (s0 ^ p + s1 ^ p) ^ (1 / p) = T / K * E := by
    have hTK : 0 ≤ T / K := by positivity
    rw [hs0', hs1', Real.mul_rpow hTK hw, Real.mul_rpow hTK hr.1, ← hu, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg hTK _) (add_nonneg (Real.rpow_nonneg hw _) hu0),
      ← Real.rpow_mul hTK, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hL]
  have hsqK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  have hPhi : Phi p r = (1 + u) ^ (1 / 2 - 1 / p) * E / Real.sqrt K := rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc r hr) hNn)
  rw [hPhi]
  have hx : (1 + u) ^ (1 / 2 - 1 / p) = Real.sqrt (1 + u) / (1 + u) ^ (1 / p) := by
    rw [Real.rpow_sub hb, Real.sqrt_eq_rpow]
  have hx2 : (1 + u) ^ (1 - 1 / p) = (1 + u) / (1 + u) ^ (1 / p) := by
    rw [Real.rpow_sub hb, Real.rpow_one]
  set g := (1 + u) ^ (1 / p) with hg
  have hgp : 0 < g := Real.rpow_pos_of_pos hb _
  rw [hx2] at h3
  rw [hx]
  have hsu : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr hb
  have e1 : Real.sqrt (1 + u) * Real.sqrt (1 + u) = 1 + u := Real.mul_self_sqrt hb.le
  have e2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hKpos.le
  -- T / √K ≤ N √(1+u)/g
  have h4 : T / Real.sqrt K ≤ N * Real.sqrt (1 + u) / g := by
    have : T * (Real.sqrt (1 + u) / Real.sqrt K) / Real.sqrt (1 + u) ≤
        N * ((1 + u) / g) / Real.sqrt (1 + u) := by gcongr
    have a1 : T * (Real.sqrt (1 + u) / Real.sqrt K) / Real.sqrt (1 + u) = T / Real.sqrt K := by
      field_simp
    have a2 : N * ((1 + u) / g) / Real.sqrt (1 + u) = N * Real.sqrt (1 + u) / g := by
      rw [div_eq_div_iff hsu.ne' hgp.ne']
      field_simp
      rw [pow_two, e1]
    rw [a1, a2] at this; exact this
  calc T / K * E = T / Real.sqrt K * (E / Real.sqrt K) := by
        rw [div_mul_div_comm, e2]; ring
    _ ≤ N * Real.sqrt (1 + u) / g * (E / Real.sqrt K) := by gcongr
    _ = Real.sqrt (1 + u) / g * E / Real.sqrt K * N := by ring



/-- Dual inequality: a certificate `V, Z` is dominated by the symmetric modulus. -/
lemma trace_ineq (X V Z : M2) (hV : Vᴴ * V = 1) (hZ : Zᴴ = Z) :
    (V * Z * X * Z).trace.re ≤ (Z * symMod X * Z).trace.re := by
  by_cases hX : X = 0
  · subst hX; simp [symMod]
  obtain ⟨W, hW1, hW2, hWX, hXW⟩ := exists_phase X hX
  set P := CFC.sqrt (Xᴴ * X) with hP
  set Q := CFC.sqrt (X * Xᴴ) with hQ
  have hPpsd : P.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hX' : Wᴴ * P = X := by rw [← hWX, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
  have hPh : Pᴴ = P := hPpsd.1
  set A := V * Z * Wᴴ with hA
  have hAh : Aᴴ = W * Z * Vᴴ := by
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h0 := (hPpsd.mul_mul_conjTranspose_same (A - Z)).trace_nonneg
  have hexp : (A - Z) * P * (A - Z)ᴴ = A * P * Aᴴ - A * P * Z - Z * P * Aᴴ + Z * P * Z := by
    rw [Matrix.conjTranspose_sub, hZ]; noncomm_ring
  have t1 : (A * P * Aᴴ).trace = (Z * Q * Z).trace := by
    have : A * P * Aᴴ = V * (Z * Q * Z * Vᴴ) := by
      rw [hAh, hA, ← hXW]
      calc V * Z * Wᴴ * P * (W * Z * Vᴴ) = V * Z * (Wᴴ * P) * W * Z * Vᴴ := by noncomm_ring
        _ = V * (Z * (X * W) * Z * Vᴴ) := by rw [hX']; noncomm_ring
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one]
  have t2 : A * P * Z = V * Z * X * Z := by
    rw [hA, Matrix.mul_assoc (V * Z), hX']
  have t3 : (Z * P * Aᴴ).trace = star (V * Z * X * Z).trace := by
    rw [← t2, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul (A * P) Z,
      Matrix.conjTranspose_mul A P, hZ, hPh, ← Matrix.mul_assoc]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, t1, t2, t3] at h0
  have h1 := (Complex.le_def.mp h0).1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at h1
  have hS : (Z * symMod X * Z).trace = (1 / 2 : ℂ) * ((Z * P * Z).trace + (Z * Q * Z).trace) := by
    rw [symMod, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_add, smul_eq_mul]
  rw [hS]
  have : ((1 / 2 : ℂ) * ((Z * P * Z).trace + (Z * Q * Z).trace)).re
      = 1 / 2 * ((Z * P * Z).trace.re + (Z * Q * Z).trace.re) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.add_re]
  rw [this]; linarith

lemma symMod_psd {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : (symMod X).PosSemidef := by
  unfold symMod
  apply Matrix.PosSemidef.smul
  · exact ((CFC.sqrt_nonneg _).posSemidef).add ((CFC.sqrt_nonneg _).posSemidef)
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)

lemma sqrt_conj {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) (hM : M.PosSemidef) :
    CFC.sqrt (Uᴴ * M * U) = Uᴴ * CFC.sqrt M * U := by
  have h1 : (Uᴴ * CFC.sqrt M * U).PosSemidef :=
    ((CFC.sqrt_nonneg M).posSemidef).conjTranspose_mul_mul_same U
  apply CFC.sqrt_unique _ h1.nonneg
  have : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  calc Uᴴ * CFC.sqrt M * U * (Uᴴ * CFC.sqrt M * U)
      = Uᴴ * CFC.sqrt M * (U * Uᴴ) * CFC.sqrt M * U := by noncomm_ring
    _ = Uᴴ * (CFC.sqrt M * CFC.sqrt M) * U := by rw [hU, Matrix.mul_one]; noncomm_ring
    _ = Uᴴ * M * U := by rw [this]

lemma symMod_conj {n : ℕ} (X U : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) :
    symMod (Uᴴ * X * U) = Uᴴ * symMod X * U := by
  have e1 : (Uᴴ * X * U)ᴴ * (Uᴴ * X * U) = Uᴴ * (Xᴴ * X) * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (Xᴴ * U) * (Uᴴ * X * U) = Uᴴ * Xᴴ * (U * Uᴴ) * X * U := by noncomm_ring
      _ = _ := by rw [hU, Matrix.mul_one]; noncomm_ring
  have e2 : (Uᴴ * X * U) * (Uᴴ * X * U)ᴴ = Uᴴ * (X * Xᴴ) * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * X * U * (Uᴴ * (Xᴴ * U)) = Uᴴ * X * (U * Uᴴ) * Xᴴ * U := by noncomm_ring
      _ = _ := by rw [hU, Matrix.mul_one]; noncomm_ring
  unfold symMod
  rw [e1, e2, sqrt_conj _ _ hU (posSemidef_conjTranspose_mul_self X),
    sqrt_conj _ _ hU (posSemidef_self_mul_conjTranspose X)]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- For every `G` there is a unitary `V` with `tr (V G)` equal to the trace norm of `G`. -/
lemma exists_dual (G : M2) : ∃ V : M2, Vᴴ * V = 1 ∧ (V * G).trace.re = tau G := by
  by_cases hG : G = 0
  · exact ⟨1, by simp, by simp [hG, tau, frob2]⟩
  obtain ⟨W, hW1, -, hWX, -⟩ := exists_phase G hG
  refine ⟨W, hW1, ?_⟩
  rw [hWX, sqrt_left hG, Matrix.trace_smul, Matrix.trace_add, trace_frob, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, smul_eq_mul]
  have ht := tau_pos hG
  have hs := tau_sq G
  rw [Fintype.card_fin, Complex.re_ofReal_mul]
  have : ((frob2 G : ℂ) + ((‖G.det‖ : ℝ) : ℂ) * ((2 : ℕ) : ℂ)).re = tau G ^ 2 := by
    rw [hs]; simp; ring
  rw [this]; field_simp

/-- The basic constraint on the sum of symmetric moduli. -/
lemma constraint {m : ℕ} (A : Fin m → M2) (z0 z1 : ℝ) :
    tau (diagonal ![(z0 : ℂ), z1] * (∑ j, A j) * diagonal ![(z0 : ℂ), z1]) ≤
      z0 ^ 2 * ((∑ j, symMod (A j)) 0 0).re + z1 ^ 2 * ((∑ j, symMod (A j)) 1 1).re := by
  set Z : M2 := diagonal ![(z0 : ℂ), z1] with hZd
  have hZ : Zᴴ = Z := by
    rw [hZd, Matrix.diagonal_conjTranspose]; congr 1; ext i; fin_cases i <;> simp
  obtain ⟨V, hV, hVt⟩ := exists_dual (Z * (∑ j, A j) * Z)
  rw [← hVt]
  have e1 : V * (Z * (∑ j, A j) * Z) = ∑ j, V * Z * A j * Z := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    noncomm_ring
  have e2 : (Z * (∑ j, symMod (A j)) * Z).trace.re =
      z0 ^ 2 * ((∑ j, symMod (A j)) 0 0).re + z1 ^ 2 * ((∑ j, symMod (A j)) 1 1).re := by
    generalize (∑ j, symMod (A j)) = D
    simp [hZd, Matrix.trace, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.sum_univ_two]
    ring
  rw [← e2, e1, Matrix.trace_sum, Complex.re_sum]
  have e3 : Z * (∑ j, symMod (A j)) * Z = ∑ j, Z * symMod (A j) * Z := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e3, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun j _ => trace_ineq (A j) V Z hV hZ

lemma tau_diag_sq (T : M2) (z0 z1 : ℝ) :
    tau (diagonal ![(z0 : ℂ), z1] * T * diagonal ![(z0 : ℂ), z1]) ^ 2 =
      (z0 ^ 2) ^ 2 * Complex.normSq (T 0 0) + (z1 ^ 2) ^ 2 * Complex.normSq (T 1 1)
      + z0 ^ 2 * z1 ^ 2 * (Complex.normSq (T 0 1) + Complex.normSq (T 1 0) + 2 * ‖T.det‖) := by
  rw [tau_sq]
  have hd : ‖(diagonal ![(z0 : ℂ), z1] * T * diagonal ![(z0 : ℂ), z1]).det‖
      = z0 ^ 2 * z1 ^ 2 * ‖T.det‖ := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    rw [← sq_abs z0, ← sq_abs z1]; ring
  rw [hd]
  simp only [frob2, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_mul, Complex.normSq_ofReal]
  ring

lemma symMod_formula {T : M2} (hT : T ≠ 0) : symMod T = ((1 / 2 * (tau T)⁻¹ : ℝ) : ℂ) •
    (Tᴴ * T + T * Tᴴ + ((2 * ‖T.det‖ : ℝ) : ℂ) • (1 : M2)) := by
  rw [symMod, sqrt_left hT, sqrt_right hT]
  push_cast
  module

/-- Exact identity / inequality at a diagonal certificate, in an eigenbasis of `symMod T`. -/
lemma tau_lower {T : M2} (hT : T ≠ 0) (s : Fin 2 → ℝ)
    (hs : symMod T = diagonal (fun i => (s i : ℂ))) (z0 z1 : ℝ) :
    s 0 + s 1 = tau T ∧
    tau (diagonal ![(z0 : ℂ), z1] * T * diagonal ![(z0 : ℂ), z1]) ^ 2 =
      (s 0 + s 1) * (z0 ^ 2 * ((s 0 - s 1) * z0 ^ 2 + 2 * s 1 * z1 ^ 2))
        + (z0 ^ 2 - z1 ^ 2) ^ 2 * Complex.normSq (T 1 1) := by
  have ht := tau_pos hT
  have h2 := tau_sq T
  rw [symMod_formula hT] at hs
  have k0 : 2 * tau T * s 0 = 2 * Complex.normSq (T 0 0) + Complex.normSq (T 0 1)
      + Complex.normSq (T 1 0) + 2 * ‖T.det‖ := by
    have e : (Tᴴ * T + T * Tᴴ + ((2 * ‖T.det‖ : ℝ) : ℂ) • (1 : M2)) 0 0 =
        ((2 * Complex.normSq (T 0 0) + Complex.normSq (T 0 1)
          + Complex.normSq (T 1 0) + 2 * ‖T.det‖ : ℝ) : ℂ) := by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, smul_eq_mul, Matrix.one_apply_eq, Complex.star_def,
        Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    have h := congrFun (congrFun hs 0) 0
    rw [Matrix.smul_apply, e, Matrix.diagonal_apply_eq, smul_eq_mul, ← Complex.ofReal_mul] at h
    rw [← Complex.ofReal_injective h]; field_simp
  have k1 : 2 * tau T * s 1 = 2 * Complex.normSq (T 1 1) + Complex.normSq (T 0 1)
      + Complex.normSq (T 1 0) + 2 * ‖T.det‖ := by
    have e : (Tᴴ * T + T * Tᴴ + ((2 * ‖T.det‖ : ℝ) : ℂ) • (1 : M2)) 1 1 =
        ((2 * Complex.normSq (T 1 1) + Complex.normSq (T 0 1)
          + Complex.normSq (T 1 0) + 2 * ‖T.det‖ : ℝ) : ℂ) := by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, smul_eq_mul, Matrix.one_apply_eq, Complex.star_def,
        Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    have h := congrFun (congrFun hs 1) 1
    rw [Matrix.smul_apply, e, Matrix.diagonal_apply_eq, smul_eq_mul, ← Complex.ofReal_mul] at h
    rw [← Complex.ofReal_injective h]; field_simp
  unfold frob2 at h2
  have hsum : s 0 + s 1 = tau T := by
    have : 2 * tau T * (s 0 + s 1) = 2 * tau T * tau T := by nlinarith [h2, k0, k1]
    exact mul_left_cancel₀ (by positivity) this
  refine ⟨hsum, ?_⟩
  rw [tau_diag_sq, hsum]
  have e0 : tau T * s 0 = Complex.normSq (T 0 0) + (Complex.normSq (T 0 1)
      + Complex.normSq (T 1 0)) / 2 + ‖T.det‖ := by linarith
  have e1 : tau T * s 1 = Complex.normSq (T 1 1) + (Complex.normSq (T 0 1)
      + Complex.normSq (T 1 0)) / 2 + ‖T.det‖ := by linarith
  have e2 : tau T * (z0 ^ 2 * ((s 0 - s 1) * z0 ^ 2 + 2 * s 1 * z1 ^ 2)) =
      z0 ^ 2 * ((tau T * s 0 - tau T * s 1) * z0 ^ 2 + 2 * (tau T * s 1) * z1 ^ 2) := by ring
  rw [e2, e0, e1]; ring

/-- The mirror image of `tau_lower`, with the roles of the two coordinates exchanged. -/
lemma tau_lower' {T : M2} (hT : T ≠ 0) (s : Fin 2 → ℝ)
    (hs : symMod T = diagonal (fun i => (s i : ℂ))) (z0 z1 : ℝ) :
    tau (diagonal ![(z0 : ℂ), z1] * T * diagonal ![(z0 : ℂ), z1]) ^ 2 =
      (s 1 + s 0) * (z1 ^ 2 * ((s 1 - s 0) * z1 ^ 2 + 2 * s 0 * z0 ^ 2))
        + (z1 ^ 2 - z0 ^ 2) ^ 2 * Complex.normSq (T 0 0) := by
  have h1 := (tau_lower hT s hs z0 z1).2
  have h2 := (tau_lower hT s hs 1 0).2
  have h3 := (tau_lower hT s hs 0 1).2
  have h4 := tau_diag_sq T 1 0
  have h5 := tau_diag_sq T 0 1
  rw [h1]
  have h6 : (s 0 + s 1) * (s 0 - s 1) + Complex.normSq (T 1 1) = Complex.normSq (T 0 0) := by
    have := h2.symm.trans h4
    norm_num at this; linarith
  rw [← h6]; ring



/-- Schatten norm of a unitarily diagonalised nonnegative matrix. -/
lemma schatten_of_diag {n : ℕ} {p : ℝ} (M U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (h : M = U * diagonal (fun i => (s i : ℂ)) * Uᴴ) :
    schatten p M = (∑ i, s i ^ p) ^ (1 / p) := by
  have hM : Mᴴ * M = U * diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    have hd : (diagonal (fun i => (s i : ℂ)))ᴴ = diagonal (fun i => (s i : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose]; congr 1
    rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hd]
    calc U * (diagonal (fun i => (s i : ℂ)) * Uᴴ) * (U * diagonal (fun i => (s i : ℂ)) * Uᴴ)
        = U * diagonal (fun i => (s i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (s i : ℂ)) * Uᴴ := by
          noncomm_ring
      _ = U * (diagonal (fun i => (s i : ℂ)) * diagonal (fun i => (s i : ℂ))) * Uᴴ := by
          rw [hU, Matrix.mul_one]; noncomm_ring
      _ = _ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 3; ext i; push_cast; ring
  have hH := isHermitian_conjTranspose_mul_self M
  have hcp : (Mᴴ * M).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((s i ^ 2 : ℝ) : ℂ)) := by
    rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots : Multiset.map (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (fun i => ((s i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    have h1 := hH.roots_charpoly_eq_eigenvalues
    have h2 : (Mᴴ * M).charpoly.roots =
        Multiset.map (fun i => ((s i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
      rw [hcp, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [← h2, h1]; rfl
  have hsum : ∑ i, Real.sqrt (hH.eigenvalues i) ^ p = ∑ i, s i ^ p := by
    have h3 := congrArg (fun m => (Multiset.map (fun z : ℂ => Real.sqrt z.re ^ p) m).sum) hroots
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h3
    have h4 : ∀ i, Real.sqrt (s i ^ 2) ^ p = s i ^ p := fun i => by rw [Real.sqrt_sq (hs i)]
    simp only [h4] at h3
    exact h3
  unfold schatten
  rw [hsum]

/-- A positive semidefinite matrix in a form suitable for `schatten_of_diag`. -/
lemma psd_diag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 ≤ s i) ∧
      M = U * diagonal (fun i => (s i : ℂ)) * Uᴴ := by
  have hH := hM.1
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), hH.eigenvalues, ?_, ?_,
    hM.eigenvalues_nonneg, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this

/-- The pinching (diagonal) inequality for the Schatten norm of a positive matrix. -/
lemma pinching {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {M V : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (hV : Vᴴ * V = 1) (_hV' : V * Vᴴ = 1) :
    (∑ i, ((Vᴴ * M * V) i i).re ^ p) ^ (1 / p) ≤ schatten p M := by
  obtain ⟨U, s, hU, hU', hs, rfl⟩ := psd_diag hM
  rw [schatten_of_diag _ U hU s hs rfl]
  have hp0 : 0 < p := by linarith
  set R := Vᴴ * U with hR
  have hR1 : R * Rᴴ = 1 := by
    rw [hR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by noncomm_ring
      _ = 1 := by rw [hU', Matrix.mul_one, hV]
  have hR2 : Rᴴ * R = 1 := mul_eq_one_comm.mp hR1
  have hrow : ∀ i, ∑ k, Complex.normSq (R i k) = 1 := fun i => by
    have := congrFun (congrFun hR1 i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 := congrArg Complex.re this
    rw [Complex.re_sum, Complex.one_re] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hcol : ∀ k, ∑ i, Complex.normSq (R i k) = 1 := fun k => by
    have := congrFun (congrFun hR2 k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 := congrArg Complex.re this
    rw [Complex.re_sum, Complex.one_re] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
  have hent : ∀ i, ((Vᴴ * (U * diagonal (fun i => (s i : ℂ)) * Uᴴ) * V) i i).re
      = ∑ k, Complex.normSq (R i k) * s k := fun i => by
    have : Vᴴ * (U * diagonal (fun i => (s i : ℂ)) * Uᴴ) * V
        = R * diagonal (fun i => (s i : ℂ)) * Rᴴ := by
      rw [hR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; noncomm_ring
    rw [this, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  apply Real.rpow_le_rpow
  · refine Finset.sum_nonneg fun i _ => Real.rpow_nonneg ?_ _
    rw [hent]; exact Finset.sum_nonneg fun k _ => mul_nonneg (Complex.normSq_nonneg _) (hs k)
  · calc ∑ i, ((Vᴴ * (U * diagonal (fun i => (s i : ℂ)) * Uᴴ) * V) i i).re ^ p
        ≤ ∑ i, ∑ k, Complex.normSq (R i k) * s k ^ p := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hent]
          exact Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ _ _
            (fun k _ => Complex.normSq_nonneg _) (hrow i) (fun k _ => hs k) hp
      _ = ∑ k, s k ^ p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, hcol, one_mul]
  · positivity

lemma schatten_pos {n : ℕ} {p : ℝ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) (h : M ≠ 0) :
    0 < schatten p M := by
  obtain ⟨U, s, hU, hU', hs, hMe⟩ := psd_diag hM
  rw [schatten_of_diag _ U hU s hs hMe]
  have : ∃ i, s i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h; rw [hMe]
    have : (diagonal fun i => (s i : ℂ)) = 0 := by ext i j; simp [Matrix.diagonal_apply, hcon]
    rw [this, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i, hi⟩ := this
  apply Real.rpow_pos_of_pos
  exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hs j) _)
    ⟨i, Finset.mem_univ _, Real.rpow_pos_of_pos (lt_of_le_of_ne (hs i) (Ne.symm hi)) _⟩

/-- **Upper bound.** -/
theorem upper_bound {p c : ℝ} (hp : 1 ≤ p) (hc : ∀ r ∈ Set.Icc (0 : ℝ) 1, Phi p r ≤ c)
    {m : ℕ} (A : Fin m → M2) :
    schatten p (symMod (∑ j, A j)) ≤ c * schatten p (∑ j, symMod (A j)) := by
  have hp0 : 0 < p := by linarith
  set T := ∑ j, A j with hT
  set D := ∑ j, symMod (A j) with hD
  have hDpsd : D.PosSemidef := Matrix.posSemidef_sum _ fun j _ => symMod_psd (A j)
  have hc0 : 0 ≤ c := by
    refine le_trans ?_ (hc 0 ⟨le_rfl, zero_le_one⟩)
    unfold Phi; rw [Real.zero_rpow hp0.ne']; norm_num
  have hDn : 0 ≤ schatten p D := by unfold schatten; positivity
  by_cases hT0 : T = 0
  · have : schatten p (symMod T) = 0 := by
      rw [hT0]
      have h0 : symMod (0 : M2) = 1 * diagonal (fun _ => ((0 : ℝ) : ℂ)) * (1 : M2)ᴴ := by
        simp [symMod]
      rw [schatten_of_diag (symMod (0 : M2)) 1 (by simp) (fun _ => 0) (fun _ => le_rfl) h0]
      simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
    rw [this]; positivity
  obtain ⟨U, s, hU, hU', hs, hSe⟩ := psd_diag (symMod_psd T)
  rw [schatten_of_diag _ U hU s hs hSe]
  set T' := Uᴴ * T * U with hT'
  have hT'0 : T' ≠ 0 := by
    intro h
    apply hT0
    have : U * T' * Uᴴ = T := by
      rw [hT']
      calc U * (Uᴴ * T * U) * Uᴴ = (U * Uᴴ) * T * (U * Uᴴ) := by noncomm_ring
        _ = T := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    rw [← this, h, Matrix.mul_zero, Matrix.zero_mul]
  have hS' : symMod T' = diagonal (fun i => (s i : ℂ)) := by
    rw [hT', symMod_conj T U hU', hSe]
    calc Uᴴ * (U * diagonal (fun i => (s i : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun i => (s i : ℂ)) * (Uᴴ * U) := by noncomm_ring
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  set D' := ∑ j, symMod (Uᴴ * A j * U) with hD'
  have hDD : D' = Uᴴ * D * U := by
    rw [hD', hD, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => symMod_conj (A j) U hU'
  have hTT : ∑ j, Uᴴ * A j * U = T' := by rw [hT', hT, Finset.mul_sum, Finset.sum_mul]
  have hD'psd : D'.PosSemidef := Matrix.posSemidef_sum _ fun j _ => symMod_psd _
  set d0 := (D' 0 0).re with hd0
  set d1 := (D' 1 1).re with hd1
  have hd0n : 0 ≤ d0 := (Complex.le_def.mp (hD'psd.diag_nonneg (i := 0))).1
  have hd1n : 0 ≤ d1 := (Complex.le_def.mp (hD'psd.diag_nonneg (i := 1))).1
  have hpin : (d0 ^ p + d1 ^ p) ^ (1 / p) ≤ schatten p D := by
    have := pinching hp hDpsd hU hU'
    rw [← hDD, Fin.sum_univ_two] at this
    exact this
  have hcon : ∀ z0 z1 : ℝ, tau (diagonal ![(z0 : ℂ), z1] * T' * diagonal ![(z0 : ℂ), z1]) ≤
      z0 ^ 2 * d0 + z1 ^ 2 * d1 := fun z0 z1 => by
    have := constraint (fun j => Uᴴ * A j * U) z0 z1
    rw [hTT] at this; exact this
  have hsum : s 0 + s 1 = tau T' := (tau_lower hT'0 s hS' 1 1).1
  have hpos : 0 < s 0 + s 1 := by rw [hsum]; exact tau_pos hT'0
  rw [Fin.sum_univ_two]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpin hc0)
  rcases le_total (s 1) (s 0) with h | h
  · refine scalar_main hp hc h (hs 1) hpos hd0n hd1n fun y0 y1 hy0 hy1 => ?_
    have h1 := hcon (Real.sqrt y0) (Real.sqrt y1)
    have h2 := (tau_lower hT'0 s hS' (Real.sqrt y0) (Real.sqrt y1)).2
    rw [Real.sq_sqrt hy0, Real.sq_sqrt hy1] at h1 h2
    refine le_trans (Real.sqrt_le_iff.mpr ⟨tau_nonneg _, ?_⟩) h1
    rw [h2]
    have := mul_nonneg (sq_nonneg (y0 - y1)) (Complex.normSq_nonneg (T' 1 1))
    linarith
  · rw [add_comm (s 0 ^ p), add_comm (d0 ^ p)]
    refine scalar_main hp hc h (hs 0) (by linarith) hd1n hd0n fun y0 y1 hy0 hy1 => ?_
    have h1 := hcon (Real.sqrt y1) (Real.sqrt y0)
    have h2 := (tau_lower hT'0 s hS' (Real.sqrt y1) (Real.sqrt y0)).2
    have h3 := (tau_lower' hT'0 s hS' (Real.sqrt y1) (Real.sqrt y0))
    rw [Real.sq_sqrt hy0, Real.sq_sqrt hy1] at h1 h3
    rw [add_comm (y0 * d1)]
    refine le_trans (Real.sqrt_le_iff.mpr ⟨tau_nonneg _, ?_⟩) h1
    rw [h3]
    have := mul_nonneg (sq_nonneg (y0 - y1)) (Complex.normSq_nonneg (T' 0 0))
    linarith



/-- complexification of a real vector -/
noncomputable def cv {n : ℕ} (u : Fin n → ℝ) : Fin n → ℂ := fun i => (u i : ℂ)

lemma star_cv {n : ℕ} (u : Fin n → ℝ) : star (cv u) = cv u := by
  ext i; simp [cv]

lemma cv_dot {n : ℕ} (u v : Fin n → ℝ) : cv u ⬝ᵥ cv v = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [cv, dotProduct]

lemma psd_vv {n : ℕ} (v : Fin n → ℝ) : (vecMulVec (cv v) (cv v)).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star (cv v)
  rwa [star_cv] at this

/-- the symmetric modulus of a balanced real rank-one matrix -/
lemma symMod_rank_one {n : ℕ} (u v : Fin n → ℝ) (h : u ⬝ᵥ u = v ⬝ᵥ v) :
    symMod (vecMulVec (cv u) (cv v)) =
      (1 / 2 : ℂ) • (vecMulVec (cv v) (cv v) + vecMulVec (cv u) (cv u)) := by
  have hX : (vecMulVec (cv u) (cv v))ᴴ = vecMulVec (cv v) (cv u) := by
    rw [Matrix.conjTranspose_vecMulVec, star_cv, star_cv]
  have hm : ∀ a b c d : Fin n → ℝ, vecMulVec (cv a) (cv b) * vecMulVec (cv c) (cv d) =
      ((b ⬝ᵥ c : ℝ) : ℂ) • vecMulVec (cv a) (cv d) := fun a b c d => by
    rw [Matrix.vecMulVec_mul_vecMulVec, cv_dot, Matrix.vecMulVec_smul]
  unfold symMod
  rw [hX, hm, hm]
  congr 2
  · exact CFC.sqrt_unique (by rw [hm, h]) (psd_vv v).nonneg
  · exact CFC.sqrt_unique (by rw [hm, h]) (psd_vv u).nonneg

lemma sum_two {m : ℕ} {β : Type*} [AddCommMonoid β] (X Y : β) (f : β → β) (hf : f 0 = 0) :
    ∑ j : Fin (m + 2), f (if j.val = 0 then X else if j.val = 1 then Y else 0) = f X + f Y := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hf]

lemma symMod_zero {n : ℕ} : symMod (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [symMod]

/-- the extremal pair, written through `s = q - h`, `t = q + h`, `b` -/
noncomputable def E1 (q h b : ℝ) : M2 := vecMulVec (cv ![q - h, b]) (cv ![-(q - h), b])
noncomputable def E2 (q h b : ℝ) : M2 := vecMulVec (cv ![q + h, -b]) (cv ![q + h, b])

lemma E_sum_symMod (q h b : ℝ) : symMod (E1 q h b) + symMod (E2 q h b) =
    diagonal (fun i => ((![2 * (q ^ 2 + h ^ 2), 2 * b ^ 2] i : ℝ) : ℂ)) := by
  rw [E1, E2, symMod_rank_one _ _ (by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring),
    symMod_rank_one _ _ (by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cv, vecMulVec_apply] <;> ring

lemma E_sum (q h b : ℝ) : E1 q h b + E2 q h b =
    !![((4 * h * q : ℝ) : ℂ), ((2 * q * b : ℝ) : ℂ); ((-(2 * q * b) : ℝ) : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1, E2, cv, vecMulVec_apply] <;> ring

lemma E_symMod (q h b : ℝ) (hq : 0 < q) (hhb : h ^ 2 + b ^ 2 = 1) :
    symMod (E1 q h b + E2 q h b) =
      diagonal (fun i => ((![2 * q * (1 + h ^ 2), 2 * q * b ^ 2] i : ℝ) : ℂ)) := by
  rw [E_sum]
  set T : M2 := !![((4 * h * q : ℝ) : ℂ), ((2 * q * b : ℝ) : ℂ); ((-(2 * q * b) : ℝ) : ℂ), 0] with hT
  have hdet : ‖T.det‖ = 4 * q ^ 2 * b ^ 2 := by
    have : T.det = ((4 * q ^ 2 * b ^ 2 : ℝ) : ℂ) := by
      rw [hT, Matrix.det_fin_two_of]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfrob : frob2 T = 16 * h ^ 2 * q ^ 2 + 8 * q ^ 2 * b ^ 2 := by
    rw [hT]; simp only [frob2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.normSq_ofReal, map_zero]; ring
  have htau : tau T = 4 * q := by
    unfold tau
    rw [hdet, hfrob, show 16 * h ^ 2 * q ^ 2 + 8 * q ^ 2 * b ^ 2 + 2 * (4 * q ^ 2 * b ^ 2)
      = (4 * q) ^ 2 by rw [show b ^ 2 = 1 - h ^ 2 by linarith]; ring,
      Real.sqrt_sq (by positivity)]
  have hT0 : T ≠ 0 := by
    intro h0
    rw [h0] at htau
    simp [tau, frob2] at htau
    linarith
  rw [symMod_formula hT0, htau, hdet]
  have t00 : T 0 0 = ((4 * h * q : ℝ) : ℂ) := by rw [hT]; rfl
  have t01 : T 0 1 = ((2 * q * b : ℝ) : ℂ) := by rw [hT]; rfl
  have t10 : T 1 0 = ((-(2 * q * b) : ℝ) : ℂ) := by rw [hT]; rfl
  have t11 : T 1 1 = ((0 : ℝ) : ℂ) := by rw [hT]; simp
  clear_value T
  have hq' : q ≠ 0 := hq.ne'
  have hb2 : b ^ 2 = 1 - h ^ 2 := by linarith
  have key : ∀ i j : Fin 2, (((1 / 2 * (4 * q)⁻¹ : ℝ) : ℂ) •
      (Tᴴ * T + T * Tᴴ + ((2 * (4 * q ^ 2 * b ^ 2) : ℝ) : ℂ) • (1 : M2))) i j =
      ((1 / 2 * (4 * q)⁻¹ * ((T 0 i).re * (T 0 j).re + (T 1 i).re * (T 1 j).re
        + ((T i 0).re * (T j 0).re + (T i 1).re * (T j 1).re)
        + 2 * (4 * q ^ 2 * b ^ 2) * (if i = j then 1 else 0)) : ℝ) : ℂ) := by
    intro i j
    have hre : ∀ k l : Fin 2, T k l = (((T k l).re : ℝ) : ℂ) := by
      intro k l
      fin_cases k <;> fin_cases l <;> simp [t00, t01, t10, t11]
    have hst : ∀ k l : Fin 2, star (T k l) = (((T k l).re : ℝ) : ℂ) := fun k l => by
      conv_lhs => rw [hre k l]
      exact Complex.conj_ofReal _
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, smul_eq_mul, Matrix.one_apply, hst]
    rw [hre 0 j, hre 1 j, hre i 0, hre i 1]
    simp only [Complex.ofReal_re]
    split_ifs <;> push_cast <;> ring
  ext i j
  rw [key]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, t00, t01, t10, Complex.ofReal_re, ite_true,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    congr 1
    field_simp
    rw [hb2]; ring
  · simp [t00, t01, t10, t11]
  · simp [t00, t01, t10, t11]
  · simp only [Fin.mk_one, t01, t10, t11, Complex.ofReal_re, ite_true,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    field_simp
    ring

lemma schatten_diag2 {p x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    schatten p (diagonal (fun i : Fin 2 => ((![x, y] i : ℝ) : ℂ))) = (x ^ p + y ^ p) ^ (1 / p) := by
  rw [schatten_of_diag _ 1 (by simp) ![x, y] (by intro i; fin_cases i <;> simp [hx, hy])
    (by simp)]
  rw [Fin.sum_univ_two]; rfl

lemma norm_scale {p a x y : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((a * x) ^ p + (a * y) ^ p) ^ (1 / p) = a * (x ^ p + y ^ p) ^ (1 / p) := by
  rw [Real.mul_rpow ha hx, Real.mul_rpow ha hy, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg ha _)
      (add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)),
    ← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Attainment.** Every value of the profile is attained by two real rank-one summands. -/
theorem attained {p r : ℝ} (hp : 1 ≤ p) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ X Y : M2, X + Y ≠ 0 ∧
      schatten p (symMod (X + Y)) / schatten p (symMod X + symMod Y) = Phi p r := by
  have hp0 : 0 < p := by linarith
  set u := r ^ p with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hr.1 p
  have hur : u ≤ r := rpow_le_self hp hr.1 hr.2
  set K := 1 + 2 * r - u with hK
  have hKpos : 0 < K := K_pos hp hr.1 hr.2
  set h := Real.sqrt ((1 - u) / K) with hh
  set b := Real.sqrt (2 * r / K) with hb
  set q := Real.sqrt ((1 + u) / K) with hq
  have hu1 : u ≤ 1 := hur.trans hr.2
  have h2 : h ^ 2 = (1 - u) / K := Real.sq_sqrt (div_nonneg (by linarith) hKpos.le)
  have b2 : b ^ 2 = 2 * r / K := Real.sq_sqrt (div_nonneg (by linarith [hr.1]) hKpos.le)
  have q2 : q ^ 2 = (1 + u) / K := Real.sq_sqrt (div_nonneg (by linarith) hKpos.le)
  have hqpos : 0 < q := Real.sqrt_pos.mpr (div_pos (by linarith) hKpos)
  have hhb : h ^ 2 + b ^ 2 = 1 := by rw [h2, b2, ← add_div, div_eq_one_iff_eq hKpos.ne', hK]; ring
  refine ⟨E1 q h b, E2 q h b, ?_, ?_⟩
  · intro h0
    have hs := E_symMod q h b hqpos hhb
    rw [h0, symMod_zero] at hs
    have e0 := congrArg (fun M : M2 => M 0 0) hs
    simp only [Matrix.zero_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at e0
    have : (2 * q * (1 + h ^ 2) : ℝ) = 0 := by exact_mod_cast e0.symm
    have : 0 < 2 * q * (1 + h ^ 2) := by positivity
    linarith
  have hb1 : (0 : ℝ) < 1 + u := by linarith
  have hw : 0 ≤ 1 + r - u := by linarith
  rw [E_symMod q h b hqpos hhb, E_sum_symMod, schatten_diag2 (by positivity) (by positivity),
    schatten_diag2 (by positivity) (by positivity)]
  have hN : ((2 * q * (1 + h ^ 2)) ^ p + (2 * q * b ^ 2) ^ p) ^ (1 / p) =
      4 * q / K * ((1 + r - u) ^ p + u) ^ (1 / p) := by
    rw [show 2 * q * (1 + h ^ 2) = 4 * q / K * (1 + r - u) by
        rw [h2]; field_simp; rw [hK]; ring,
      show 2 * q * b ^ 2 = 4 * q / K * r by rw [b2]; ring,
      norm_scale hp0 (by positivity) hw hr.1]
  have hDn : ((2 * (q ^ 2 + h ^ 2)) ^ p + (2 * b ^ 2) ^ p) ^ (1 / p) =
      4 / K * (1 + u) ^ (1 / p) := by
    rw [show 2 * (q ^ 2 + h ^ 2) = 4 / K * 1 by rw [q2, h2]; ring,
      show 2 * b ^ 2 = 4 / K * r by rw [b2]; ring,
      norm_scale hp0 (by positivity) zero_le_one hr.1, Real.one_rpow]
  rw [hN, hDn]
  have hg : 0 < (1 + u) ^ (1 / p) := Real.rpow_pos_of_pos hb1 _
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  have hPhi : Phi p r = (1 + u) ^ (1 / 2 - 1 / p) * ((1 + r - u) ^ p + u) ^ (1 / p) / Real.sqrt K := rfl
  rw [hPhi, Real.rpow_sub hb1, ← Real.sqrt_eq_rpow, hq, Real.sqrt_div hb1.le]
  field_simp

/-- The set of admissible ratios in the definition of `c_p^sym(m,n)`. -/
def ratios (p : ℝ) (m n : ℕ) : Set ℝ :=
  {x | ∃ A : Fin m → Matrix (Fin n) (Fin n) ℂ, A ≠ 0 ∧
    x = schatten p (symMod (∑ j, A j)) / schatten p (∑ j, symMod (A j))}

/-- `c_p^sym(m,n)` -/
noncomputable def cSym (p : ℝ) (m n : ℕ) : ℝ := sSup (ratios p m n)

lemma schatten_nonneg {n : ℕ} (p : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ schatten p X := by
  unfold schatten; positivity

/-- **MI-09 in dimension two, all `1 ≤ p < ∞` and all `m ≥ 2`.**  The supremum is a maximum and
equals the maximum over `r ∈ [0,1]` of the explicit function `Phi p r`. -/
theorem MI09_dimension_two {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 2 ≤ m) :
    ∃ c, IsGreatest (Phi p '' Set.Icc 0 1) c ∧ IsGreatest (ratios p m 2) c := by
  obtain ⟨c, hc⟩ := exists_max hp
  have hc' : ∀ r ∈ Set.Icc (0 : ℝ) 1, Phi p r ≤ c := fun r hr => hc.2 ⟨r, hr, rfl⟩
  refine ⟨c, hc, ?_, ?_⟩
  · obtain ⟨r, hr, hrc⟩ := hc.1
    obtain ⟨X, Y, hXY, hval⟩ := attained hp hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine ⟨fun j => if j.val = 0 then X else if j.val = 1 then Y else 0, ?_, ?_⟩
    · intro h0
      apply hXY
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      rw [e0, e1, add_zero]
    · have e1 := sum_two (m := k) X Y (fun Z => Z) rfl
      have e2 := sum_two (m := k) X Y symMod symMod_zero
      rw [e1, e2, hval, hrc]
  · rintro x ⟨A, -, rfl⟩
    exact div_le_of_le_mul₀ (schatten_nonneg _ _)
      (by
        have hp0 : 0 < p := by linarith
        refine le_trans ?_ (hc' 0 ⟨le_rfl, zero_le_one⟩)
        unfold Phi; rw [Real.zero_rpow hp0.ne']; norm_num)
      (upper_bound hp hc' A)

/-- The supremum form. -/
theorem cSym_dimension_two {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 2 ≤ m) :
    cSym p m 2 = sSup (Phi p '' Set.Icc 0 1) := by
  obtain ⟨c, h1, h2⟩ := MI09_dimension_two hp hm
  rw [cSym, h2.csSup_eq, h1.csSup_eq]

/-- The denominators occurring in `ratios` are positive, so no division by zero is hidden. -/
theorem denominator_pos {p : ℝ} {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : A ≠ 0) :
    0 < schatten p (∑ j, symMod (A j)) := by
  apply schatten_pos (Matrix.posSemidef_sum _ fun j _ => symMod_psd (A j))
  intro h0
  apply hA
  have htr : ∑ j, (symMod (A j)).trace.re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, h0, Matrix.trace_zero, Complex.zero_re]
  have hn : ∀ j, 0 ≤ (symMod (A j)).trace.re := fun j =>
    (Complex.le_def.mp (symMod_psd (A j)).trace_nonneg).1
  ext1 j
  have hj : (symMod (A j)).trace.re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn j).mp htr j (Finset.mem_univ j)
  have hj2 : (symMod (A j)).trace = 0 := by
    have := (Complex.le_def.mp (symMod_psd (A j)).trace_nonneg).2
    exact Complex.ext hj this.symm
  have h3 : symMod (A j) = 0 := (symMod_psd (A j)).trace_eq_zero_iff.mp hj2
  have h4 : CFC.sqrt ((A j)ᴴ * A j) = 0 := by
    have hP : (CFC.sqrt ((A j)ᴴ * A j)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have hQ : (CFC.sqrt (A j * (A j)ᴴ)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have h5 : CFC.sqrt ((A j)ᴴ * A j) + CFC.sqrt (A j * (A j)ᴴ) = 0 := by
      unfold symMod at h3
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    have h6 := congrArg Matrix.trace h5
    rw [Matrix.trace_add, Matrix.trace_zero] at h6
    have a := hP.trace_nonneg
    have b := hQ.trace_nonneg
    have h7 : (CFC.sqrt ((A j)ᴴ * A j)).trace = 0 := by
      apply le_antisymm _ a
      rw [eq_neg_of_add_eq_zero_left h6]
      exact neg_nonpos.mpr b
    exact hP.trace_eq_zero_iff.mp h7
  have h5 : (A j)ᴴ * A j = 0 := by
    have := CFC.sqrt_mul_sqrt_self ((A j)ᴴ * A j) (posSemidef_conjTranspose_mul_self (A j)).nonneg
    rw [← this, h4, Matrix.mul_zero]
  rw [Pi.zero_apply]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp h5



/-! ### The Frobenius norm `p = 2` in closed form -/

lemma Phi_two (r : ℝ) :
    Phi 2 r = Real.sqrt ((1 + 2 * r - 2 * r ^ 3 + r ^ 4) / (1 + 2 * r - r ^ 2)) := by
  have hr : r ^ (2 : ℝ) = r ^ 2 := Real.rpow_two r
  have hw : (1 + r - r ^ 2) ^ (2 : ℝ) = (1 + r - r ^ 2) ^ 2 := Real.rpow_two _
  have hN : (0 : ℝ) ≤ (1 + r - r ^ 2) ^ 2 + r ^ 2 := by positivity
  unfold Phi
  rw [hr, hw, show (1 / 2 - 1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_div hN]
  congr 2; ring

/-- **`p = 2`, `n = 2`, every `m ≥ 2`.**  `c_2^sym(m,2)² ` is the unique positive root of
`x³ + 16 x² - 8 x - 10`. -/
theorem frobenius_dimension_two {m : ℕ} (hm : 2 ≤ m) :
    0 < cSym 2 m 2 ^ 2 ∧
      (cSym 2 m 2 ^ 2) ^ 3 + 16 * (cSym 2 m 2 ^ 2) ^ 2 - 8 * (cSym 2 m 2 ^ 2) - 10 = 0 := by
  -- the critical point
  have hcont : ContinuousOn (fun r : ℝ => r ^ 3 - 3 * r ^ 2 - r + 1) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun r : ℝ => r ^ 3 - 3 * r ^ 2 - r + 1).continuousOn
  have hivt := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont
  obtain ⟨r, hr, hr0⟩ := hivt (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  simp only at hr0
  set K := 1 + 2 * r - r ^ 2 with hK
  set N := 1 + 2 * r - 2 * r ^ 3 + r ^ 4 with hN
  have hKpos : 0 < K := by rw [hK]; nlinarith [hr.1, hr.2]
  have hNpos : 0 < N := by
    rw [hN]; nlinarith [hr.1, hr.2, pow_nonneg hr.1 3, pow_nonneg hr.1 4,
      mul_nonneg (pow_nonneg hr.1 2) (sub_nonneg.mpr hr.2),
      mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  have hmax : ∀ s ∈ Set.Icc (0 : ℝ) 1, Phi 2 s ≤ Phi 2 r := by
    intro s hs
    rw [Phi_two s, Phi_two r]
    apply Real.sqrt_le_sqrt
    have hKs : 0 < 1 + 2 * s - s ^ 2 := by nlinarith [hs.1, hs.2]
    rw [div_le_div_iff₀ hKs hKpos]
    have hQ : 0 ≤ (1 - s) * (1 - r) ^ 2 + s * (2 * r ^ 2) + K * (s * (1 - s)) := by
      have a1 := sub_nonneg.mpr hs.2
      have a2 := hs.1
      positivity
    have hid : N * (1 + 2 * s - s ^ 2) - (1 + 2 * s - 2 * s ^ 3 + s ^ 4) * K =
        (s - r) ^ 2 * ((1 - s) * (1 - r) ^ 2 + s * (2 * r ^ 2) + K * (s * (1 - s))) := by
      rw [hN, hK]
      linear_combination (-2 * s * (r - s) * (s - 1)) * hr0
    have := mul_nonneg (sq_nonneg (s - r)) hQ
    linarith
  have hsup : cSym 2 m 2 = Phi 2 r := by
    rw [cSym_dimension_two (by norm_num) hm]
    exact IsGreatest.csSup_eq ⟨⟨r, hr, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax s hs⟩
  have hsq : cSym 2 m 2 ^ 2 = N / K := by
    rw [hsup, Phi_two r, Real.sq_sqrt (div_nonneg hNpos.le hKpos.le)]
  rw [hsq]
  refine ⟨div_pos hNpos hKpos, ?_⟩
  have hpoly : N ^ 3 + 16 * N ^ 2 * K - 8 * N * K ^ 2 - 10 * K ^ 3 = 0 := by
    rw [hN, hK]
    linear_combination (r ^ 9 - 3 * r ^ 8 - 12 * r ^ 7 + 54 * r ^ 6 - 52 * r ^ 5 - 30 * r ^ 4
      + 46 * r ^ 3 + 8 * r ^ 2 - 7 * r - 1) * hr0
  have : (N / K) ^ 3 + 16 * (N / K) ^ 2 - 8 * (N / K) - 10 =
      (N ^ 3 + 16 * N ^ 2 * K - 8 * N * K ^ 2 - 10 * K ^ 3) / K ^ 3 := by
    field_simp
  rw [this, hpoly, zero_div]

/-- The cubic has exactly one positive root, so `frobenius_dimension_two` determines the constant. -/
theorem cubic_unique {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : x ^ 3 + 16 * x ^ 2 - 8 * x - 10 = 0) (h2 : y ^ 3 + 16 * y ^ 2 - 8 * y - 10 = 0) : x = y := by
  have hxy : 0 < x * y := mul_pos hx hy
  have key : (x - y) * (x * y * (x + y + 16) + 10) = 0 := by
    linear_combination y * h1 - x * h2
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · have : 0 < x * y * (x + y + 16) + 10 := by positivity
    linarith



/-! ### Every dimension `n ≥ 3`: an improved lower bound -/

/-- a real vector supported on the first three coordinates -/
def vec3 (k : ℕ) (x y z : ℝ) : Fin (k + 3) → ℝ :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else if i.val = 2 then z else 0

lemma sum_fin3 {k : ℕ} (f : Fin (k + 3) → ℝ) (hf : ∀ i : Fin (k + 3), 3 ≤ i.val → f i = 0) :
    ∑ i, f i = f 0 + f (Fin.succ 0) + f (Fin.succ (Fin.succ 0)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have : ∑ i : Fin k, f i.succ.succ.succ = 0 := Finset.sum_eq_zero fun i _ => hf _ (by
    simp only [Fin.val_succ]; omega)
  rw [this]; ring

lemma vec3_zero (k : ℕ) (x y z : ℝ) : vec3 k x y z 0 = x := by simp [vec3]
lemma vec3_one (k : ℕ) (x y z : ℝ) : vec3 k x y z (Fin.succ 0) = y := by simp [vec3]
lemma vec3_two (k : ℕ) (x y z : ℝ) : vec3 k x y z (Fin.succ (Fin.succ 0)) = z := by
  unfold vec3; simp only [Fin.val_succ, Fin.val_zero]; norm_num
lemma vec3_rest (k : ℕ) (x y z : ℝ) {i : Fin (k + 3)} (hi : 3 ≤ i.val) : vec3 k x y z i = 0 := by
  simp [vec3, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega]

lemma vec3_dot (k : ℕ) (x y z x' y' z' : ℝ) :
    vec3 k x y z ⬝ᵥ vec3 k x' y' z' = x * x' + y * y' + z * z' := by
  unfold dotProduct
  rw [sum_fin3 _ (fun i hi => by rw [vec3_rest k x y z hi, zero_mul])]
  simp only [vec3_zero, vec3_one, vec3_two]

lemma vec3_nonneg (k : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (i : Fin (k + 3)) :
    0 ≤ vec3 k x y z i := by
  unfold vec3; split_ifs <;> first | assumption | exact le_rfl

lemma vmv {n : ℕ} (a b c d : Fin n → ℝ) : vecMulVec (cv a) (cv b) * vecMulVec (cv c) (cv d) =
    ((b ⬝ᵥ c : ℝ) : ℂ) • vecMulVec (cv a) (cv d) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, cv_dot, Matrix.vecMulVec_smul]

noncomputable def X3 (k : ℕ) (a : ℝ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ :=
  vecMulVec (cv (vec3 k a 1 0)) (cv (vec3 k 0 1 a))
noncomputable def Y3 (k : ℕ) (a : ℝ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ :=
  vecMulVec (cv (vec3 k a (-1) 0)) (cv (vec3 k 0 1 (-a)))

lemma X3Y3_symMod (k : ℕ) (a : ℝ) : symMod (X3 k a) + symMod (Y3 k a) =
    diagonal (fun i => ((vec3 k (a ^ 2) 2 (a ^ 2) i : ℝ) : ℂ)) := by
  rw [X3, Y3, symMod_rank_one _ _ (by rw [vec3_dot, vec3_dot]; ring),
    symMod_rank_one _ _ (by rw [vec3_dot, vec3_dot]; ring)]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, cv, smul_eq_mul,
    Matrix.diagonal_apply, vec3, Fin.ext_iff]
  split_ifs <;> first | omega | (push_cast; ring1)

lemma X3Y3_sum (k : ℕ) (a : ℝ) : X3 k a + Y3 k a =
    vecMulVec (cv (vec3 k (2 * a) 0 0)) (cv (vec3 k 0 1 0)) +
    vecMulVec (cv (vec3 k 0 (2 * a) 0)) (cv (vec3 k 0 0 1)) := by
  ext i j
  simp only [X3, Y3, Matrix.add_apply, vecMulVec_apply, cv, vec3]
  split_ifs <;> first | omega | (push_cast; ring1)

/-- a matrix with diagonal Gram matrices -/
lemma symMod_of_diag {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h1 : Xᴴ * X = diagonal (fun i => ((x i ^ 2 : ℝ) : ℂ)))
    (h2 : X * Xᴴ = diagonal (fun i => ((y i ^ 2 : ℝ) : ℂ))) :
    symMod X = diagonal (fun i => (((x i + y i) / 2 : ℝ) : ℂ)) := by
  have key : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
      CFC.sqrt (diagonal (fun i => ((w i ^ 2 : ℝ) : ℂ))) = diagonal (fun i => ((w i : ℝ) : ℂ)) := by
    intro w hw
    refine CFC.sqrt_unique ?_ (Matrix.PosSemidef.diagonal fun i => ?_).nonneg
    · rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; push_cast; ring
    · show (0 : ℂ) ≤ ((w i : ℝ) : ℂ)
      exact_mod_cast hw i
  unfold symMod
  rw [h1, h2, key x hx, key y hy, Matrix.diagonal_add, ← Matrix.diagonal_smul]
  congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma X3Y3_total (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : symMod (X3 k a + Y3 k a) =
    diagonal (fun i => ((vec3 k a (2 * a) a i : ℝ) : ℂ)) := by
  rw [X3Y3_sum]
  set T := vecMulVec (cv (vec3 k (2 * a) 0 0)) (cv (vec3 k 0 1 0)) +
    vecMulVec (cv (vec3 k 0 (2 * a) 0)) (cv (vec3 k 0 0 1)) with hT
  have hc : Tᴴ = vecMulVec (cv (vec3 k 0 1 0)) (cv (vec3 k (2 * a) 0 0)) +
      vecMulVec (cv (vec3 k 0 0 1)) (cv (vec3 k 0 (2 * a) 0)) := by
    rw [hT, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
      Matrix.conjTranspose_vecMulVec, star_cv, star_cv, star_cv, star_cv]
  have h1 : Tᴴ * T = diagonal (fun i => ((vec3 k 0 (2 * a) (2 * a) i ^ 2 : ℝ) : ℂ)) := by
    rw [hc, hT, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, vmv, vmv, vmv, vmv]
    simp only [vec3_dot]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, cv, smul_eq_mul,
      Matrix.diagonal_apply, vec3, Fin.ext_iff]
    split_ifs <;> first | omega | (push_cast; ring1)
  have h2 : T * Tᴴ = diagonal (fun i => ((vec3 k (2 * a) (2 * a) 0 i ^ 2 : ℝ) : ℂ)) := by
    rw [hc, hT, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, vmv, vmv, vmv, vmv]
    simp only [vec3_dot]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, cv, smul_eq_mul,
      Matrix.diagonal_apply, vec3, Fin.ext_iff]
    split_ifs <;> first | omega | (push_cast; ring1)
  rw [symMod_of_diag T _ _ (vec3_nonneg k le_rfl (by linarith) (by linarith))
    (vec3_nonneg k (by linarith) (by linarith) le_rfl) h1 h2]
  congr 1; ext i
  simp only [vec3]
  split_ifs <;> (push_cast; ring1)

lemma schatten_vec3 {p : ℝ} (hp : 0 < p) (k : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    schatten p (diagonal (fun i => ((vec3 k x y z i : ℝ) : ℂ))) =
      (x ^ p + y ^ p + z ^ p) ^ (1 / p) := by
  rw [schatten_of_diag _ 1 (by simp) (vec3 k x y z) (vec3_nonneg k hx hy hz) (by simp),
    sum_fin3 _ (fun i hi => by rw [vec3_rest k x y z hi, Real.zero_rpow hp.ne'])]
  simp only [vec3_zero, vec3_one, vec3_two]

/-- **Every `n ≥ 3`, `m ≥ 2`, `1 ≤ p < ∞`.**  The value
`(2^((p-3)/2) + 2^(-(p+1)/2))^(1/p) = ((2^(p/2) + 2^(1-p/2)) / (2√2))^(1/p)` is attained as a ratio,
hence is a lower bound for `c_p^sym(m,n)`. -/
theorem lower_bound_three {p : ℝ} (hp : 1 ≤ p) {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ((2 : ℝ) ^ ((p - 3) / 2) + (2 : ℝ) ^ (-(p + 1) / 2)) ^ (1 / p) ∈ ratios p m n := by
  have hp0 : 0 < p := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2) with ha
  have hapos : 0 < a := Real.rpow_pos_of_pos two_pos _
  refine ⟨fun j => if j.val = 0 then X3 k a else if j.val = 1 then Y3 k a else 0, ?_, ?_⟩
  · intro h0
    have e0 := congrFun h0 0
    simp only [Fin.val_zero, ite_true, Pi.zero_apply] at e0
    have e1 := congrFun (congrFun e0 0) 1
    simp [X3, vecMulVec_apply, cv, vec3] at e1
    exact hapos.ne' e1
  · have e1 := sum_two (m := l) (X3 k a) (Y3 k a) (fun Z => Z) rfl
    have e2 := sum_two (m := l) (X3 k a) (Y3 k a) symMod symMod_zero
    rw [e1, e2, X3Y3_total k hapos.le, X3Y3_symMod,
      schatten_vec3 hp0 k hapos.le (by linarith) hapos.le,
      schatten_vec3 hp0 k (by positivity) two_pos.le (by positivity),
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    have h1 : a ^ p = (2 : ℝ) ^ ((p - 1) / 2) := by
      rw [ha, ← Real.rpow_mul two_pos.le]; congr 1; field_simp
    have h2 : (a ^ 2) ^ p = (2 : ℝ) ^ (p - 1) := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; field_simp
    rw [Real.mul_rpow two_pos.le hapos.le, h1, h2]
    have h3 : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by rw [Real.rpow_sub_one two_ne_zero]
    have h4 : (2 : ℝ) ^ ((p - 3) / 2) = (2 : ℝ) ^ ((p - 1) / 2) / 2 := by
      rw [show (p - 3) / 2 = (p - 1) / 2 - 1 by ring, Real.rpow_sub_one two_ne_zero]
    have h5 : (2 : ℝ) ^ (-(p + 1) / 2) = (2 : ℝ) ^ ((p - 1) / 2) / (2 : ℝ) ^ p := by
      rw [← Real.rpow_sub two_pos]; congr 1; ring
    have h6 : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos _
    rw [h3, h4, h5]
    field_simp
    ring

/-- The bound of `lower_bound_three` improves the published lower bound
`((2^(p/2) + 2^(1-p/2))/3)^(1/p)` by exactly the factor `(3/(2√2))^(1/p) > 1`. -/
theorem improves_published (p : ℝ) :
    ((2 : ℝ) ^ ((p - 3) / 2) + (2 : ℝ) ^ (-(p + 1) / 2)) ^ (1 / p) =
      (3 / (2 * Real.sqrt 2)) ^ (1 / p) *
        (((2 : ℝ) ^ (p / 2) + (2 : ℝ) ^ (1 - p / 2)) / 3) ^ (1 / p) ∧
      1 < 3 / (2 * Real.sqrt 2) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  constructor
  · rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have h1 : (2 : ℝ) ^ ((p - 3) / 2) = (2 : ℝ) ^ (p / 2) / (2 * Real.sqrt 2) := by
      rw [show (p - 3) / 2 = p / 2 - (1 + 1 / 2) by ring, Real.rpow_sub two_pos,
        Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have h2 : (2 : ℝ) ^ (-(p + 1) / 2) = (2 : ℝ) ^ (1 - p / 2) / (2 * Real.sqrt 2) := by
      rw [show -(p + 1) / 2 = (1 - p / 2) - (1 + 1 / 2) by ring, Real.rpow_sub two_pos,
        Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h1, h2]; field_simp
  · rw [lt_div_iff₀ (by positivity)]
    have : Real.sqrt 2 < 1.5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith


end MI09

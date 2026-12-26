import Lee.Localize
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
For fixed off-diagonal block, minimize the negative Schatten moment on
the unitary orbit of the top-left block. At the minimum the gradient's
top-left block commutes with the variable. A two-eigenbasis tangent bound
suffices, also when the matrix at the minimum has a kernel.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

open Lee.Block Matrix Filter Topology NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Lee.Cert

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {p : ℝ}

private theorem back_trace_cfc (ha : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = spectralSum f A := by
  rw [ha.cfc_eq, spectralSum_eq _ ha, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    trace_diagonal, Complex.re_sum]
  rfl

private theorem back_trace_mul (ha : A.IsHermitian) (hb : B.IsHermitian) (f g : ℝ → ℝ) :
    ((cfc f A * cfc g B).trace).re =
      ∑ i, ∑ j, (f (ha.eigenvalues i) * g (hb.eigenvalues j)) *
        Complex.normSq ((star (ha.eigenvectorUnitary : Matrix ι ι ℂ) * hb.eigenvectorUnitary) i j) := by
  let U := (ha.eigenvectorUnitary : Matrix ι ι ℂ)
  let V := (hb.eigenvectorUnitary : Matrix ι ι ℂ)
  let T := star U * V
  let D := diagonal (fun i => (f (ha.eigenvalues i) : ℂ))
  let E := diagonal (fun i => (g (hb.eigenvalues i) : ℂ))
  have he : (cfc f A * cfc g B).trace = ((D * T) * (E * Tᴴ)).trace := by
    rw [ha.cfc_eq, hb.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
    change (U * D * star U * (V * E * star V)).trace = _
    rw [Matrix.mul_assoc U D, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [T, ← Matrix.star_eq_conjTranspose, star_mul, star_star, Matrix.mul_assoc]
  rw [he, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show D = _ from rfl, show E = _ from rfl, diagonal_mul, diagonal_mul,
    conjTranspose_apply, Complex.star_def, mul_mul_mul_comm, Complex.mul_conj, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem back_young (hp : 1 < p) (a b : ℝ) :
    -p * (max (-a) 0 ^ (p-1) * b) ≤ (p-1) * max (-a) 0 ^ p + max (-b) 0 ^ p := by
  let q := p / (p - 1)
  have ht := sub_pos.mpr hp
  have hp0 := zero_lt_one.trans hp
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    unfold q
    field_simp
    ring
  have hy := Real.young_inequality_of_nonneg
    (Real.rpow_nonneg (le_max_right (-a) 0) (p-1)) (le_max_right (-b) 0) hpq.symm
  rw [← Real.rpow_mul (le_max_right _ _), show (p-1) * q = p from mul_div_cancel₀ _ ht.ne'] at hy
  unfold q at hy
  rw [div_div_eq_mul_div, ← add_div, le_div_iff₀ hp0] at hy
  have he := mul_le_mul_of_nonneg_left (le_max_left (-b) 0)
    (Real.rpow_nonneg (le_max_right (-a) 0) (p-1))
  linarith [mul_le_mul_of_nonneg_left he hp0.le]

private theorem back_linear (hp : 1 < p) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    -p * ((cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) A * B).trace).re ≤
      (p-1) * negTrace p A + negTrace p B := by
  let h := fun x : ℝ => max (-x) 0 ^ (p-1)
  let f := fun x : ℝ => max (-x) 0 ^ p
  have he :
      negTrace p A = (cfc (fun x : ℝ => max (-x) 0 ^ p) A * cfc (1 : ℝ → ℝ) B).trace.re := by
    rw [cfc_one ℝ B hb.isSelfAdjoint, Matrix.mul_one, back_trace_cfc ha]
    rfl
  have hf : negTrace p B = (cfc (1 : ℝ → ℝ) A * cfc f B).trace.re := by
    rw [cfc_one ℝ A ha.isSelfAdjoint, Matrix.one_mul, back_trace_cfc hb]
    rfl
  have hg := back_trace_mul ha hb h id
  rw [cfc_id ℝ B hb.isSelfAdjoint] at hg
  rw [he, hf, hg, back_trace_mul ha hb, back_trace_mul ha hb,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.one_apply, mul_one, one_mul, id_eq, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  rw [mul_assoc]
  exact back_young hp _ _

private theorem back_cont_power (hp : 0 ≤ p) :
    Continuous (fun x : ℝ => max (-x) 0 ^ p) :=
  Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hp)

private theorem back_self (hp : 1 < p) (ha : A.IsHermitian) :
    ((cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) A * A).trace).re = -negTrace p A := by
  let f := fun x : ℝ => max (-x) 0 ^ (p-1)
  have he := cfc_mul f id A (back_cont_power (sub_nonneg.mpr hp.le)).continuousOn
    continuous_id.continuousOn
  rw [cfc_id ℝ A ha.isSelfAdjoint] at he
  rw [← he, back_trace_cfc ha, negTrace, spectralSum_eq _ ha, spectralSum_eq _ ha,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f, id_eq]
  rcases le_total (ha.eigenvalues i) 0 with hi|hi
  · have hh := Real.rpow_add_of_nonneg (neg_nonneg.mpr hi) (sub_nonneg.mpr hp.le)
      (show (0:ℝ) ≤ 1 by norm_num)
    rw [max_eq_left (neg_nonneg.mpr hi), sub_add_cancel, Real.rpow_one, mul_neg] at *
    rw [hh, neg_neg]
  · rw [max_eq_right (neg_nonpos.mpr hi), Real.zero_rpow (sub_pos.mpr hp).ne',
      Real.zero_rpow (zero_lt_one.trans hp).ne', zero_mul, neg_zero]

/-- At the higher trace value, the supporting linear functional gives
a one-sided constraint on motion away from a minimum. -/
theorem back_tangent (hp : 1 < p) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : negTrace p B ≤ negTrace p A) :
    0 ≤ ((cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) A * (B-A)).trace).re := by
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, back_self hp ha]
  apply nonneg_of_mul_nonneg_right _ (zero_lt_one.trans hp)
  linarith [back_linear hp ha hb]

private theorem back_block_trace (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (Q R Z : Matrix ι ι ℂ) :
    (M * (linearize Q Z - linearize R Z)).trace =
      (M.toBlocks₁₁ * (Q - R)).trace := by
  have he : linearize Q Z - linearize R Z =
      fromBlocks (Q-R) 0 0 (0 : Matrix ι ι ℂ) := by
    rw [linearize, linearize, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [he]
  conv_lhs => arg 1; arg 1; rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.trace]

private theorem back_compact : CompactSpace (Matrix.unitaryGroup ι ℂ) := by
  let S := (unitary (Matrix ι ι ℂ) : Set (Matrix ι ι ℂ))
  have hs : IsClosed S := by
    change IsClosed ({U : Matrix ι ι ℂ | star U * U = 1} ∩ {U | U * star U = 1})
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hb : S ⊆ Metric.closedBall 0 1 := by
    intro U hU
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases subsingleton_or_nontrivial (Matrix ι ι ℂ) with h|h
    · rw [Subsingleton.elim U 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hU).le
  exact isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).of_isClosed_subset hs hb)

private theorem back_cont {X : Type} [TopologicalSpace X] {R : X → Matrix ι ι ℂ}
    (Z : Matrix ι ι ℂ) (hR : Continuous R) (h : ∀ x, (R x).IsHermitian) (hp : 0 ≤ p) :
    Continuous (fun x => cfc (fun z : ℝ => max (-z) 0 ^ p) (linearize (R x) Z)) := by
  exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) _ (by simp)
    (hR.matrix_fromBlocks continuous_const continuous_const continuous_const)
    (fun x => (Lee.Block.hermitian (h x) Z).isSelfAdjoint) (back_cont_power hp).continuousOn

private theorem back_cont_trace {X : Type} [TopologicalSpace X] {R : X → Matrix ι ι ℂ}
    (Z : Matrix ι ι ℂ) (hR : Continuous R) (h : ∀ x, (R x).IsHermitian) (hp : 0 ≤ p) :
    Continuous (fun x => negTrace p (linearize (R x) Z)) := by
  have he : ∀ x, negTrace p (linearize (R x) Z) =
      (cfc (fun z : ℝ => max (-z) 0 ^ p) (linearize (R x) Z)).trace.re :=
    fun x => (back_trace_cfc (Lee.Block.hermitian (h x) Z) _).symm
  simp_rw [he]
  exact Complex.continuous_re.comp (back_cont Z hR h hp).matrix_trace

private theorem back_path_le (hp : 1 < p) (Z : Matrix ι ι ℂ)
    {R : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ} (hR : Continuous R)
    (h : ∀ t, (R t).IsHermitian) (hd : HasDerivAt R D 0)
    (hmin : ∀ t, negTrace p (linearize (R 0) Z) ≤ negTrace p (linearize (R t) Z)) :
    ((cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) (linearize (R 0) Z)).toBlocks₁₁ * D).trace.re ≤ 0 := by
  let G := fun t => (cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) (linearize (R t) Z)).toBlocks₁₁
  have hg : Continuous G :=
    (back_cont Z hR h (sub_nonneg.mpr hp.le)).matrix_submatrix Sum.inl Sum.inl
  have hd' : Tendsto (fun t : ℝ => t⁻¹ • (R t - R 0)) (𝓝[>] 0) (𝓝 D) := by
    simpa only [zero_add] using hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have he : Continuous (fun X : Matrix ι ι ℂ => X.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hl := (he.tendsto _).comp (((hg.tendsto 0).mono_left nhdsWithin_le_nhds).mul hd')
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hh := back_tangent hp (Lee.Block.hermitian (h t) Z) (Lee.Block.hermitian (h 0) Z) (hmin t)
  rw [back_block_trace] at hh
  change 0 ≤ (G t * (R 0 - R t)).trace.re at hh
  rw [← neg_sub, Matrix.mul_neg, trace_neg, Complex.neg_re, neg_nonneg] at hh
  change (G t * (t⁻¹ • (R t - R 0))).trace.re ≤ 0
  rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hh

omit [DecidableEq ι] in
private theorem back_commute {Q D : Matrix ι ι ℂ}
    (hq : Q.IsHermitian) (hd : D.IsHermitian)
    (h : ∀ J : Matrix ι ι ℂ, star J = -J → (D * (J * Q - Q * J)).trace.re ≤ 0) :
    Commute Q D := by
  let J := D * Q - Q * D
  have hj : star J = -J := by
    unfold J
    rw [star_sub, star_mul, star_mul, show star Q = Q from hq.isSelfAdjoint, show star D = D from hd.isSelfAdjoint, neg_sub]
  have he : (D * (J * Q - Q * J)).trace = (Jᴴ * J).trace := by
    rw [← Matrix.star_eq_conjTranspose, hj, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc,
      trace_mul_cycle D J Q, ← Matrix.mul_assoc, ← trace_sub, ← Matrix.sub_mul, ← neg_sub (D * Q)]
  have hle := h J hj
  rw [he] at hle
  have hn := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self J).trace_nonneg
  have hz : J = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp
    (Complex.ext (hle.antisymm hn.1) hn.2.symm)
  exact (sub_eq_zero.mp hz).symm

private theorem back_orbit_min (hp : 1 < p) {Q Z : Matrix ι ι ℂ} (hq : Q.IsHermitian)
    (hmin : ∀ V : Matrix.unitaryGroup ι ℂ,
      negTrace p (linearize Q Z) ≤
        negTrace p (linearize ((V : Matrix ι ι ℂ) * Q * (V : Matrix ι ι ℂ)ᴴ) Z)) :
    Commute Q (cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) (linearize Q Z)).toBlocks₁₁ := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have hM : (cfc (fun x : ℝ => max (-x) 0 ^ (p-1)) (linearize Q Z)).IsHermitian :=
    IsSelfAdjoint.isHermitian (cfc_predicate _ _)
  apply back_commute hq (hM.submatrix Sum.inl)
  intro J hJ
  let V := fun t : ℝ => exp (t • J)
  let R := fun t : ℝ => V t * Q * star (V t)
  have he : R 0 = Q := by simp [R, V]
  have hc : Continuous R := by
    have hv : Continuous V := exp_continuous.comp (continuous_id.smul continuous_const)
    exact (hv.mul continuous_const).mul hv.star
  have hh (t) : (R t).IsHermitian := (hq.isSelfAdjoint.conjugate _).isHermitian
  have hd : HasDerivAt R (J * Q - Q * J) 0 := by
    have h₁ : HasDerivAt V J 0 := by
      simpa only [zero_smul, exp_zero, Matrix.one_mul] using
        hasDerivAt_exp_smul_const J (0:ℝ)
    have h₂ : HasDerivAt (fun t => star (V t)) (-J) 0 := by
      simp only [V, star_exp, star_smul, star_trivial, hJ]
      simpa only [zero_smul, exp_zero, Matrix.one_mul] using
        hasDerivAt_exp_smul_const (-J) (0:ℝ)
    simpa only [R, show V 0 = 1 from by simp [V], star_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_neg, sub_eq_add_neg] using (h₁.mul_const Q).fun_mul h₂
  have hm (t : ℝ) : negTrace p (linearize (R 0) Z) ≤ negTrace p (linearize (R t) Z) := by
    rw [he]
    have hv : V t ∈ Matrix.unitaryGroup ι ℂ :=
      exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr
        (by rw [star_smul, star_trivial, hJ, smul_neg]))
    exact hmin ⟨V t,hv⟩
  have hl := back_path_le hp Z hc hh hd hm
  rw [he] at hl
  exact hl

/-- A minimizing point of the orbit can be chosen with stationary upper block.
The argument allows any off-diagonal block, including singular matrices. -/
theorem back_stationary {n : ℕ} {p : ℝ} (hp : 1 < p) (_hp' : p < 2)
    {Q Z : Matrix (Fin n) (Fin n) ℂ} (hq : Q.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      let R := (U : Matrix (Fin n) (Fin n) ℂ) * Q * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
      let M := cfc (fun x : ℝ => (max (-x) 0) ^ (p-1)) (linearize R Z)
      negTrace p (linearize R Z) ≤ negTrace p (linearize Q Z) ∧ Commute R M.toBlocks₁₁ := by
  let R := fun U : Matrix.unitaryGroup (Fin n) ℂ =>
    (U : Matrix (Fin n) (Fin n) ℂ) * Q * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
  have hr (U) : (R U).IsHermitian := (hq.isSelfAdjoint.conjugate _).isHermitian
  have hc : Continuous R := (continuous_subtype_val.mul continuous_const).mul
    continuous_subtype_val.star
  let _ : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := back_compact
  obtain ⟨U, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (back_cont_trace Z hc hr (zero_lt_one.trans hp).le).continuousOn
  have hu' (W) : negTrace p (linearize (R U) Z) ≤ negTrace p (linearize (R W) Z) :=
    hu (Set.mem_univ W)
  refine ⟨U, ?_, back_orbit_min hp (hr U) ?_⟩
  · have h₁ : R 1 = Q := by
      change 1 * Q * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ = Q
      simp
    simpa only [h₁] using hu' 1
  intro V
  have h₂ : R (V * U) = (V : Matrix (Fin n) (Fin n) ℂ) * R U *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    simp only [R, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simpa only [h₂] using hu' (V*U)

end Lee.Cert

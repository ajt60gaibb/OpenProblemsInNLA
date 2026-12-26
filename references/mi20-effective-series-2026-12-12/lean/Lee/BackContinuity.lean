import Lee.Localize
import Lee.Schatten

/-! Continuity of the Hermitian trace functionals used in the block reductions. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert
open Lee.Block Matrix NLA.MI20 Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}

theorem spectralSum_eq_re_trace_cfc (f : ℝ → ℝ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : spectralSum f A = (Matrix.trace (cfc f A)).re := by
  rw [spectralSum_eq _ hA, hA.cfc_eq]
  change _ = (Matrix.trace ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *
    diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ))).re
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal,
    Complex.re_sum]
  simp

theorem continuousOn_spectralSum {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (spectralSum (ι := ι) f) {A | A.IsHermitian} := by
  have hc : ContinuousOn (fun A : Matrix ι ι ℂ => cfc f A) {A | A.IsHermitian} :=
    ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) f (a := id)
      (by simp) continuousOn_id (fun _ ha => Matrix.IsHermitian.isSelfAdjoint ha) hf.continuousOn
  have ht : Continuous (fun A : Matrix ι ι ℂ => (Matrix.trace A).re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact (ht.comp_continuousOn hc).congr fun _ ha => spectralSum_eq_re_trace_cfc f ha

theorem continuous_negTrace_linearize (hp : 0 < p) {Q : Matrix ι ι ℂ}
    (hq : Q.IsHermitian) : Continuous (fun Z => negTrace p (linearize Q Z)) := by
  have hf : Continuous (fun x : ℝ => max (-x) 0 ^ p) :=
    (continuous_id.neg.max continuous_const).rpow_const (fun _ => Or.inr hp.le)
  exact (continuousOn_spectralSum hf).comp_continuous
    (show Continuous (linearize Q) by unfold linearize; fun_prop)
    (fun Z => hermitian hq Z)

theorem tendsto_fidelityPower (hp : 0 < p)
    {X Y : Matrix ι ι ℂ} {A B : ℕ → Matrix ι ι ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (hxa : Tendsto A atTop (𝓝 X)) (hyb : Tendsto B atTop (𝓝 Y)) :
    Tendsto (fun i => fidelityPower p (A i) (B i)) atTop (𝓝 (fidelityPower p X Y)) := by
  have hc : ContinuousOn (CFC.sqrt : Matrix ι ι ℂ → _) {T | T.PosSemidef} := by
    simp_rw [show (CFC.sqrt : Matrix ι ι ℂ → _) = fun T => cfc NNReal.sqrt T from
      funext fun _ => CFC.sqrt_eq_cfc]
    exact ContinuousOn.cfc_nnreal_of_mem_nhdsSet (s := Set.univ) NNReal.sqrt (a := id)
      (by simp) continuousOn_id (fun _ h => Matrix.PosSemidef.nonneg h)
  have hc' : Tendsto (fun i => CFC.sqrt (B i)) atTop (𝓝 (CFC.sqrt Y)) :=
    (hc Y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyb
      (Eventually.of_forall hb))
  have hs {P R : Matrix ι ι ℂ} (h : P.PosSemidef) :
      (CFC.sqrt R * P * CFC.sqrt R).IsHermitian := by
    have H := h.conjTranspose_mul_mul_same (CFC.sqrt R)
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq] at H
    exact H.isHermitian
  have hd := continuousOn_spectralSum (ι := ι)
    (Real.continuous_rpow_const (div_nonneg hp.le (by norm_num : (0 : ℝ) ≤ 2)))
  exact (hd _ (hs (R := Y) hx)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((hc'.mul hxa).mul hc')
      (Eventually.of_forall fun i => hs (ha i)))

end Lee.Cert

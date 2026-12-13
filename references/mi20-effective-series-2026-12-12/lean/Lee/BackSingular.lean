import Lee.BackSubseq

/-! Reduction from arbitrary positive semidefinite inputs to positive definite inputs.
The trace controls Y along the approximating sequence. Because X − Y is fixed,
a single convergent subsequence of Y suffices. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert
open Lee.Block Matrix NLA.MI20 Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem fromBlock_of_posDef {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (h : ∀ (n : ℕ) (Q Z : Matrix (Fin n) (Fin n) ℂ), Q.IsHermitian → Z.PosDef →
      ∃ X Y : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef ∧ Y.PosSemidef ∧ X-Y = Q ∧
        fidelityPower p X Y = schattenNorm p Z ^ p ∧
        spectralSum (fun z => z ^ p) Y ≤ negTrace p (linearize Q Z)) :
    FromBlock p := by
  rintro ⟨n,Q,Z,hq,hz⟩
  have hp0 := zero_lt_one.trans hp
  have hh (i : ℕ) := h n Q (regularize Z i) hq (regularize_posDef hz i)
  choose X Y hx hy he hf hg using hh
  have ht := tendsto_regularize Z
  have hc : Tendsto (fun i => negTrace p (linearize Q (regularize Z i))) atTop
      (𝓝 (negTrace p (linearize Q Z))) :=
    ((continuous_negTrace_linearize hp0 hq).tendsto Z).comp ht
  have hb (i : ℕ) : schattenNorm p (Y i) ^ p ≤ negTrace p (linearize Q (regularize Z i)) :=
    (schatten_eq_spectral_pow hp0 (hy i)).le.trans (hg i)
  obtain ⟨A,φ,hφ,hA⟩ := schatten_subseq hp hp' hc hb
  have hB : Tendsto (X ∘ φ) atTop (𝓝 (Q + A)) := by
    refine (hA.const_add Q).congr' (Eventually.of_forall fun i => ?_)
    exact (sub_eq_iff_eq_add.mp (he (φ i))).symm
  have hya := posSemidef_of_tendsto hA (fun i => hy (φ i))
  have hxb := posSemidef_of_tendsto hB (fun i => hx (φ i))
  refine ⟨Q+A, A, hxb, hya, add_sub_cancel_right Q A, ?_, ?_⟩
  · have H := tendsto_fidelityPower hp0 hxb hya (fun i => hx (φ i))
      (fun i => hy (φ i)) hB hA
    have H' := (((continuous_schattenNorm n hp0).tendsto Z).comp (ht.comp
      hφ.tendsto_atTop)).rpow_const (Or.inr hp0.le)
    exact tendsto_nhds_unique (H.congr' (Eventually.of_forall fun i => hf (φ i))) H'
  · change spectralSum _ A ≤ negTrace p (linearize Q Z)
    rw [← schatten_eq_spectral_pow hp0 hya]
    exact le_of_tendsto_of_tendsto'
      ((((continuous_schattenNorm n hp0).tendsto A).comp hA).rpow_const (Or.inr hp0.le))
      (hc.comp hφ.tendsto_atTop) (fun i => hb (φ i))

end Lee.Cert

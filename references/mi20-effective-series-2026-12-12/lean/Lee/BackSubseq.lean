import Lee.BackContinuity
import Lee.Round
import Lee.Compare
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compactness and positive definite approximation for the two block transfers. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert
open Lee.Block Matrix NLA.MI20 Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
variable {n : ℕ} {p : ℝ}

/- Extract a convergent subsequence from a trace-power bound with convergent right side. -/
open scoped Matrix.Norms.Elementwise in
theorem schatten_subseq (hp : 1 < p) (hp' : p < 2)
    {F : ℕ → Matrix (Fin n) (Fin n) ℂ} {g : ℕ → ℝ} {a : ℝ}
    (hg : Tendsto g atTop (𝓝 a)) (h : ∀ i, schattenNorm p (F i) ^ p ≤ g i) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 A) := by
  let C := (|a| + 1) ^ p⁻¹
  have hp0 := zero_lt_one.trans hp
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have HE : ∀ᶠ i in atTop, F i ∈ Metric.closedBall 0 C := by
    filter_upwards [hg.eventually_lt_const
      (show a < |a|+1 from (le_abs_self a).trans_lt (by linarith))] with i hi
    have H := Internal.schattenNorm_nonneg p (F i)
    have hF : schattenNorm p (F i) ≤ C := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg H p)
        ((h i).trans hi.le) (inv_nonneg.mpr hp0.le)
      rwa [Real.rpow_rpow_inv H hp0.ne'] at hh
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hC]
    exact fun j k => (entry_le_hs (F i) j k).trans
      ((hs_le_schatten hp.le hp'.le _).trans hF)
  obtain ⟨A, _, φ, hφ, hA⟩ := (isCompact_closedBall _ _).tendsto_subseq' HE.frequently
  exact ⟨A, φ, hφ, hA⟩

theorem schatten_eq_spectral_pow (hp : 0 < p) {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.PosSemidef) :
    schattenNorm p A ^ p = spectralSum (fun x => x ^ p) A := by
  have hn : 0 ≤ ∑ i, ha.isHermitian.eigenvalues i ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha.eigenvalues_nonneg i) _
  rw [spectralSum_eq _ ha.isHermitian, Internal.schattenNorm_posSemidef ha, one_div,
    Real.rpow_inv_rpow hn hp.ne']

/-- Add a vanishing scalar multiple of the identity. -/
def regularize (Z : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) :=
  Z + (1 / ((i:ℝ) + 1)) • (1 : Matrix (Fin n) (Fin n) ℂ)

theorem regularize_posDef {Z : Matrix (Fin n) (Fin n) ℂ} (hz : Z.PosSemidef) (i : ℕ) :
    (regularize Z i).PosDef :=
  PosDef.posSemidef_add hz (PosDef.one.smul (by positivity : 0 < 1 / ((i:ℝ)+1)))

theorem tendsto_regularize (Z : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (regularize Z) atTop (𝓝 Z) := by
  have hh : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold regularize
  simpa only [zero_smul, add_zero] using
    (hh.smul_const (1 : Matrix (Fin n) (Fin n) ℂ)).const_add Z

open scoped Matrix.Norms.L2Operator in
theorem posSemidef_of_tendsto {F : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} (h : Tendsto F atTop (𝓝 A)) (hf : ∀ i, (F i).PosSemidef) :
    A.PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (ge_of_tendsto' h (fun i => (hf i).nonneg))

end Lee.Cert

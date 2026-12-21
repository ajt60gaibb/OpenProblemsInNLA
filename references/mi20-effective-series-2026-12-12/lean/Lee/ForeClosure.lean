import Lee.ForeMin
import Lee.BackContinuity

/-! Compactness of block witnesses when the prescribed difference and the two traces vary. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Fore
open Lee.Block Matrix NLA.MI20 Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {p : ℝ}

/-- The block matrix and its negative trace power vary continuously along Hermitian
differences. The block size is twice the original matrix size. -/
theorem tendsto_block_negTrace (hp : 0 < p) {Q Z : Mat n} {Qs Zs : ℕ → Mat n}
    (hq : Q.IsHermitian) (hqs : ∀ i, (Qs i).IsHermitian)
    (tq : Tendsto Qs atTop (𝓝 Q)) (tz : Tendsto Zs atTop (𝓝 Z)) :
    Tendsto (fun i => negTrace p (linearize (Qs i) (Zs i))) atTop
      (𝓝 (negTrace p (linearize Q Z))) := by
  have hc : Continuous (fun x : Mat n × Mat n => linearize x.1 x.2) := by
    unfold linearize
    fun_prop
  have ht : Tendsto (fun i => linearize (Qs i) (Zs i)) atTop (𝓝 (linearize Q Z)) :=
    (hc.tendsto (Q,Z)).comp (tq.prodMk_nhds tz)
  have hf : Continuous (fun x : ℝ => max (-x) 0 ^ p) :=
    (continuous_id.neg.max continuous_const).rpow_const (fun _ => Or.inr hp.le)
  exact ((Cert.continuousOn_spectralSum hf) _ (hermitian hq Z)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
      (Eventually.of_forall fun i => hermitian (hqs i) (Zs i)))

/-- Pass to limits both in the penalization parameter and at singular input pairs. -/
theorem closed_witness (hp : 1 < p) {Q : Mat n} {u v : ℝ}
    {Qs : ℕ → Mat n} {us vs : ℕ → ℝ}
    (hq : Q.IsHermitian) (hqs : ∀ i, (Qs i).IsHermitian)
    (tq : Tendsto Qs atTop (𝓝 Q)) (tu : Tendsto us atTop (𝓝 u))
    (tv : Tendsto vs atTop (𝓝 v))
    (h : ∀ i, ∃ Z : Mat n, Z.PosSemidef ∧ schattenNorm p Z ^ p = us i ∧
      negTrace p (linearize (Qs i) Z) ≤ vs i) :
    ∃ Z : Mat n, Z.PosSemidef ∧ schattenNorm p Z ^ p = u ∧
      negTrace p (linearize Q Z) ≤ v := by
  choose Zs hz hu hv using h
  obtain ⟨b,hb⟩ := tu.bddAbove_range
  have hp0 := zero_lt_one.trans hp
  have hk : ∀ i, Zs i ∈ Metric.closedBall (0 : Mat n) (b ^ p⁻¹) := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (op_le_schatten hp (Zs i)).trans ?_
    have h₀ := Internal.schattenNorm_nonneg p (Zs i)
    have h₁ := Real.rpow_le_rpow (Real.rpow_nonneg h₀ p)
      ((hu i).le.trans (hb (Set.mem_range_self i))) (inv_nonneg.mpr hp0.le)
    rw [Real.rpow_rpow_inv h₀ hp0.ne'] at h₁
    exact h₁
  obtain ⟨Z,_,φ,hφ,tz⟩ := (isCompact_closedBall _ _).tendsto_subseq hk
  have ts := hφ.tendsto_atTop
  refine ⟨Z, Matrix.nonneg_iff_posSemidef.mp
    (ge_of_tendsto' tz (fun i => (hz (φ i)).nonneg)), ?_, ?_⟩
  · have ht := (((continuous_schattenNorm n hp0).tendsto Z).comp tz).rpow_const
      (Or.inr hp0.le)
    exact tendsto_nhds_unique ht ((tu.comp ts).congr (fun i => (hu (φ i)).symm))
  · exact le_of_tendsto_of_tendsto'
      (tendsto_block_negTrace hp0 hq (fun i => hqs (φ i)) (tq.comp ts) tz)
      (tv.comp ts) (fun i => hv (φ i))

end Lee.Fore

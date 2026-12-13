import Lee.ForeVar
import Lee.ForePenalty
import Lee.ForeClosure
import Lee.BackSubseq

/-!
Forward block transfer.  Minimize a penalized trace among positive pairs
with a fixed product spectrum.  Stationarity symmetrizes that product
without changing the difference of the minimizing pair.  Let the penalty
increase to infinity, then remove the positive definite regularization.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.Fore
open Lee.Block Lee.Cert Matrix NLA.MI20 Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {X Y : Mat n} {p a : ℝ}

/-- The penalty produces a block with the correct numerator, no larger
denominator, and an explicitly controlled difference error. -/
theorem approximate (hp : 1 < p) (ha : 0 < a) (hx : X.PosDef) (hy : Y.PosDef) :
    ∃ Q : Mat n, Q.IsHermitian ∧
      ‖Q - (X-Y)‖ ≤ Real.sqrt ((schattenNorm p Y ^ p) / a) ∧
      ∃ Z : Mat n, Z.PosSemidef ∧
        schattenNorm p Z ^ p = fidelityPower p X Y ∧
        negTrace p (linearize Q Z) ≤ spectralSum (fun x => x ^ p) Y := by
  obtain ⟨R,S,hr,hs,hc,ho⟩ := exists_optimal hp ha hx.posSemidef hy.posSemidef
  have hd := pos_of_fixed_product hx hy hs hc
  obtain ⟨D,hD,he⟩ := stationarity hp ha (hx.isHermitian.sub hy.isHermitian) hr hs ho
  obtain ⟨Z,hz,hu,hv⟩ := stationary_block (zero_lt_one.trans hp) hr hd hD he
  obtain ⟨hv',hq⟩ := cost_bounds hp ha hx.posSemidef hy.posSemidef hs hc ho
  exact ⟨R-S, hr.isHermitian.sub hs.isHermitian, hq, Z, hz,
    hu.trans (fidelity_fixed_product p hy.posSemidef hs hc), hv.le.trans hv'⟩

theorem positive_transfer (hp : 1 < p) (hx : X.PosDef) (hy : Y.PosDef) :
    ∃ Z : Mat n, Z.PosSemidef ∧
      schattenNorm p Z ^ p = fidelityPower p X Y ∧
      negTrace p (linearize (X-Y) Z) ≤ spectralSum (fun x => x ^ p) Y := by
  choose Q hq hδ hw using fun i : ℕ =>
    approximate hp (show 0 < (i:ℝ)+1 by positivity) hx hy
  exact closed_witness hp (hx.isHermitian.sub hy.isHermitian) hq
    (penalty_tendsto _ hδ) tendsto_const_nhds tendsto_const_nhds hw

/-- The forward transfer for all finite complex positive pairs. -/
theorem toBlock (hp : 1 < p) : ToBlock p := by
  intro n X Y hx hy
  have hp0 := zero_lt_one.trans hp
  have hxi (i : ℕ) := (regularize_posDef hx i).posSemidef
  have hyi (i : ℕ) := (regularize_posDef hy i).posSemidef
  have hq (i : ℕ) := (hxi i).isHermitian.sub (hyi i).isHermitian
  have tq := (tendsto_regularize X).sub (tendsto_regularize Y)
  have tu := tendsto_fidelityPower hp0 hx hy hxi hyi
    (tendsto_regularize X) (tendsto_regularize Y)
  have tv : Tendsto (fun i => spectralSum (fun x => x ^ p) (regularize Y i))
      atTop (𝓝 (spectralSum (fun x => x ^ p) Y)) := by
    have hc := continuousOn_spectralSum (ι := Fin n) (Real.continuous_rpow_const hp0.le)
    exact (hc Y hy.isHermitian).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_regularize Y)
        (Eventually.of_forall fun i => (hyi i).isHermitian))
  exact closed_witness hp (hx.isHermitian.sub hy.isHermitian) hq tq tu tv
    (fun i => positive_transfer hp (regularize_posDef hx i) (regularize_posDef hy i))

end Lee.Fore

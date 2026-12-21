import Lee.ForeMin
import Lee.ForeSylvester

/-! Quadratic penalization of the fixed-difference constraint.  For a
positive definite input the product spectrum fixes a strictly positive
determinant, including at the penalized minimizer. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.Fore
open Lee.Block Matrix NLA.MI20 NLA.MI20.Internal Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {X Y R S : Mat n} {p a : ℝ}

theorem pos_of_fixed_product (hx : X.PosDef) (hy : Y.PosDef)
    (hs : S.PosSemidef) (hc : (R*S).charpoly = (X*Y).charpoly) : S.PosDef := by
  have he : (R*S).det = (X*Y).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hc, ← Matrix.det_eq_sign_charpoly_coeff]
  have h : (R*S).det ≠ 0 := by
    rw [he, Matrix.det_mul]
    exact mul_ne_zero (hx.posSemidef.posDef_iff_det_ne_zero.mp hx)
      (hy.posSemidef.posDef_iff_det_ne_zero.mp hy)
  rw [Matrix.det_mul] at h
  exact hs.posDef_iff_det_ne_zero.mpr (right_ne_zero_of_mul h)

theorem fidelity_fixed_product (p : ℝ) (hy : Y.PosSemidef) (hs : S.PosSemidef)
    (hc : (R*S).charpoly = (X*Y).charpoly) :
    fidelityPower p R S = fidelityPower p X Y := by
  unfold fidelityPower spectralSum
  rw [sandwich_charpoly _ hs, sandwich_charpoly _ hy, hc]

theorem cost_bounds (hp : 1 < p) (ha : 0 < a)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hs : S.PosSemidef)
    (hc : (R*S).charpoly = (X*Y).charpoly) (ho : Optimal p a (X-Y) R S) :
    spectralSum (fun x => x ^ p) S ≤ spectralSum (fun x => x ^ p) Y ∧
    ‖R-S-(X-Y)‖ ≤ Real.sqrt ((schattenNorm p Y ^ p) / a) := by
  have he := ho X Y hx hy hc.symm
  have hp0 := zero_lt_one.trans hp
  constructor
  · rw [cost, cost, ← NLA.MI20.schattenNorm_two_sq, sub_self (X-Y)] at he
    simp only [Matrix.conjTranspose_zero, Matrix.trace_zero,
      Complex.zero_re, mul_zero, add_zero] at he
    exact (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans he
  · rw [cost_eq hp0 _ _ _ hs, cost_eq hp0 _ _ _ hy, sub_self (X-Y),
      NLA.MI20.schattenNorm_two_sq (0 : Mat n)] at he
    simp only [Matrix.conjTranspose_zero, Matrix.trace_zero,
      Complex.zero_re, mul_zero, add_zero] at he
    refine (op_le_schatten (by norm_num : (1:ℝ) < 2) _).trans ?_
    rw [Real.le_sqrt (schattenNorm_nonneg _ _)
      (div_nonneg (Real.rpow_nonneg (schattenNorm_nonneg _ _) _) ha.le),
      le_div_iff₀ ha, mul_comm]
    exact (le_add_of_nonneg_left (Real.rpow_nonneg (schattenNorm_nonneg _ _) _)).trans he

theorem penalty_tendsto {Q : Mat n} {T : ℕ → Mat n} (b : ℝ)
    (h : ∀ i, ‖T i - Q‖ ≤ Real.sqrt (b / ((i:ℝ)+1))) :
    Tendsto T atTop (𝓝 Q) := by
  have ha : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun i : ℕ => b / ((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha
  have hs : Tendsto (fun i : ℕ => Real.sqrt (b / ((i:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hb.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => norm_nonneg _) h)

end Lee.Fore

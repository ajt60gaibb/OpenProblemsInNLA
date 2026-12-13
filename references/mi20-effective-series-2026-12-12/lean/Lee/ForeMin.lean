import Lee.ForeBase
import Lee.Compare
import Lee.Schatten
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compactness and existence of minimizers for the penalized forward transfer. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Fore
open Lee.Block Matrix NLA.MI20 NLA.MI20.Internal Set
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {p a : ℝ} {X Y : Mat n}

/-- The operator norm is bounded by the unnormalized Schatten norm. -/
theorem op_le_schatten (hp : 1 < p) (X : Mat n) : ‖X‖ ≤ schattenNorm p X := by
  rcases subsingleton_or_nontrivial (Mat n) with h | h
  · rw [Subsingleton.elim X 0, norm_zero]
    exact schattenNorm_nonneg _ _
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  have he := CStarAlgebra.norm_mem_spectrum_of_nonneg _ h.nonneg
  rw [h.isHermitian.spectrum_real_eq_range_eigenvalues] at he
  obtain ⟨i, hi⟩ := he
  have hs : singularValue X i = ‖X‖ := by
    change Real.sqrt (h.isHermitian.eigenvalues i) = _
    rw [hi, ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [← hs]
  exact singularValue_le_schatten (zero_lt_one.trans hp) X i

theorem cost_eq (hp : 0 < p) (a : ℝ) (Q X : Mat n) {Y : Mat n} (hy : Y.PosSemidef) :
    cost p a Q X Y = schattenNorm p Y ^ p + a * schattenNorm 2 (X-Y-Q) ^ 2 := by
  have hy' : 0 ≤ ∑ i, hy.isHermitian.eigenvalues i ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy.eigenvalues_nonneg i) _
  rw [cost, NLA.MI20.schattenNorm_two_sq, spectralSum_eq _ hy.isHermitian,
    schattenNorm_posSemidef hy, one_div, Real.rpow_inv_rpow hy' hp.ne']

/-- The characteristic polynomial constraint is closed without selecting eigenvalues. -/
private theorem closed_constraint (T : Mat n) :
    IsClosed {z : Mat n × Mat n | (z.1*z.2).charpoly = T.charpoly} := by
  have h : {z : Mat n × Mat n | (z.1*z.2).charpoly = T.charpoly} =
      {z : Mat n × Mat n | ∀ t : ℂ, (z.1*z.2).charpoly.eval t = T.charpoly.eval t} := by
    ext z
    exact ⟨fun hz t => congrArg (Polynomial.eval t) hz, fun hz => Polynomial.funext hz⟩
  rw [h, ofPred_forall]
  refine isClosed_iInter fun t => isClosed_eq ?_ continuous_const
  simp only [Matrix.eval_charpoly]
  exact (continuous_const.sub (continuous_fst.mul continuous_snd)).matrix_det

/-- On positive pairs this continuous function equals the cost. -/
private def objective (p a : ℝ) (Q : Mat n) (z : Mat n × Mat n) : ℝ :=
  schattenNorm p z.2 ^ p + a * schattenNorm 2 (z.1 - z.2 - Q) ^ 2

private theorem objective_cont (hp : 0 < p) (a : ℝ) (Q : Mat n) :
    Continuous (objective p a Q) := by
  have h1 := (continuous_schattenNorm n hp).comp
    (continuous_snd : Continuous (fun z : Mat n × Mat n => z.2))
  have h2 := (continuous_schattenNorm n (show (0:ℝ) < 2 by norm_num)).comp
    (show Continuous (fun z : Mat n × Mat n => z.1-z.2-Q) by fun_prop)
  exact (h1.rpow_const (fun _ => Or.inr hp.le)).add
    (continuous_const.mul (h2.pow 2))

private theorem objective_bound (hp : 1 < p) (ha : 0 < a) (Q : Mat n)
    (z : Mat n × Mat n) (b : ℝ) (hz : objective p a Q z ≤ b) :
    ‖z‖ ≤ Real.sqrt (b / a) + ‖Q‖ + b ^ (1 / p) := by
  let D := z.1 - z.2 - Q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS := Real.rpow_nonneg (schattenNorm_nonneg p z.2) p
  have hD := mul_nonneg ha.le (sq_nonneg (schattenNorm 2 D))
  change schattenNorm p z.2 ^ p + a * schattenNorm 2 D ^ 2 ≤ b at hz
  have hb : 0 ≤ b := (add_nonneg hS hD).trans hz
  have hY : ‖z.2‖ ≤ b ^ (1 / p) := by
    refine (op_le_schatten hp z.2).trans ?_
    have h := Real.rpow_le_rpow hS ((le_add_of_nonneg_right hD).trans hz)
      (one_div_nonneg.mpr hp0.le)
    rw [one_div, Real.rpow_rpow_inv (schattenNorm_nonneg p z.2) hp0.ne'] at h
    rwa [one_div]
  have hd : ‖D‖ ≤ Real.sqrt (b / a) := by
    refine (op_le_schatten (by norm_num : (1:ℝ) < 2) D).trans ?_
    rw [Real.le_sqrt (schattenNorm_nonneg _ _) (div_nonneg hb ha.le),
      le_div_iff₀ ha, mul_comm]
    exact (le_add_of_nonneg_left hS).trans hz
  rw [Prod.norm_def]
  apply max_le
  · have he : z.1 = D + Q + z.2 := by simp [D]
    calc
      ‖z.1‖ = ‖D + Q + z.2‖ := congrArg _ he
      _ ≤ ‖D + Q‖ + ‖z.2‖ := norm_add_le _ _
      _ ≤ Real.sqrt (b/a) + ‖Q‖ + b ^ (1/p) :=
        add_le_add ((norm_add_le _ _).trans (add_le_add_left hd _)) hY
  · exact hY.trans (le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- Penalized minimization among positive pairs with a fixed product spectrum. -/
theorem exists_optimal (hp : 1 < p) (ha : 0 < a) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    ∃ R S : Mat n, R.PosSemidef ∧ S.PosSemidef ∧ (R*S).charpoly = (X*Y).charpoly ∧
      Optimal p a (X-Y) R S := by
  let Q := X-Y
  let F := objective p a Q
  let b := F (X,Y)
  let K := {z : Mat n × Mat n | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧
    (z.1*z.2).charpoly = (X*Y).charpoly ∧ F z ≤ b}
  have hp0 := zero_lt_one.trans hp
  have hF : Continuous F := objective_cont hp0 a Q
  have hcl : IsClosed K := by
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        ((closed_constraint (X*Y)).inter (isClosed_le hF continuous_const)))
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : Mat n × Mat n)
      (Real.sqrt (b/a) + ‖Q‖ + b ^ (1/p))).of_isClosed_subset hcl ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact objective_bound hp ha Q z b hz.2.2.2
  have h0 : (X,Y) ∈ K := ⟨hx.nonneg,hy.nonneg,rfl,le_rfl⟩
  obtain ⟨⟨R,S⟩,hRS,hMin⟩ := hK.exists_isMinOn ⟨_,h0⟩ hF.continuousOn
  have hs : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hRS.2.1
  refine ⟨R,S,Matrix.nonneg_iff_posSemidef.mp hRS.1,hs,hRS.2.2.1,?_⟩
  intro U V hu hv he
  rw [cost_eq hp0 a _ _ hs, cost_eq hp0 a _ _ hv]
  change F (R,S) ≤ F (U,V)
  rcases le_total (F (U,V)) b with h | h
  · exact hMin (show (U,V) ∈ K from ⟨hu.nonneg,hv.nonneg,he.trans hRS.2.2.1,h⟩)
  · exact hRS.2.2.2.trans h

end Lee.Fore

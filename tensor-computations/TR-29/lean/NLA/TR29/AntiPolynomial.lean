import NLA.TR29.AntiMoment

/-! Simultaneously choose a finite chart where no anti-diagonal determinant vanishes. -/

noncomputable section

namespace NLA.TR29

open MvPolynomial

private abbrev ChartRing (k : ℕ) := MvPolynomial (Fin k) ℂ

def denominator {k r : ℕ} (z : Fin r → Fin k → ℂ) (j : Fin k) (l : Fin r) : ChartRing k :=
  X j + C (z l j)

/-- Multivariate polynomial numerator for the rational anti-diagonal matrix. -/
def antiNumerator {k r : ℕ} (d : Fin k → ℕ) (w : Fin r → ℂ) (z : Fin r → Fin k → ℂ)
    (i : Fin k) : Matrix (Fin (2 ^ (k - 1))) (Fin (2 ^ (k - 1))) (ChartRing k) :=
  fun u v => ∑ l, C (w l * z l i ^ (d i + 1)) *
    (∏ j ∈ Finset.univ.erase i, C (z l j ^ (extraExponent i 0 (otherEquiv i u) j +
        extraExponent i 0 (otherEquiv i v) j)) * denominator z j l ^ (d j - 2)) *
    ∏ m ∈ Finset.univ.erase l, denominator z i m

private theorem antiNumerator_det_ne_zero {k r : ℕ} {d : Fin k → ℕ} {γ : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (hm : MomentRule d γ w z) (i : Fin k) : (antiNumerator d w z i).det ≠ 0 := by
  let F : ChartRing k →+* PowerSeries ℂ :=
    eval₂Hom PowerSeries.C (fun j => if j = i then PowerSeries.X else 1)
  have hF : F.mapMatrix (antiNumerator d w z i) =
      clearedSeries (d i) (fun l => z l i)
        (fun l => (antiNode d w z (fun _ => 1) i l).submatrix (otherEquiv i) (otherEquiv i)) := by
    apply Matrix.ext
    intro u v
    change F (antiNumerator d w z i u v) = _
    simp only [antiNumerator, clearedSeries, Matrix.submatrix, antiNode, otherPolynomial,
      chartPoly_eval, map_sum, map_mul, map_prod, map_pow, F, denominator, map_add, eval₂Hom_C,
      eval₂Hom_X', ite_true]
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    simp only [Matrix.of_apply, map_mul, map_prod]
    have hprod :
        (∏ j ∈ Finset.univ.erase i,
          PowerSeries.C (z l j) ^ (extraExponent i 0 (otherEquiv i u) j + extraExponent i 0 (otherEquiv i v) j) *
          ((if j = i then PowerSeries.X else 1) + PowerSeries.C (z l j)) ^ (d j - 2)) =
        ∏ j ∈ Finset.univ.erase i, PowerSeries.C
          (z l j ^ (extraExponent i 0 (otherEquiv i u) j + extraExponent i 0 (otherEquiv i v) j) *
            (1 + z l j) ^ (d j - 2)) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_erase.mp hj).1, ← map_one PowerSeries.C, ← map_add, ← map_pow, ← map_pow, ← map_mul]
    rw [hprod]
    simp_rw [map_mul]
    ac_rfl
  intro h
  have hf := congrArg F h
  rw [map_zero, RingHom.map_det, hF] at hf
  exact antiSeries_det_ne_zero hd hm i (fun _ => one_ne_zero) hf

/-- The complex anti-diagonal matrix in an admissible chart. -/
def antiMatrix {k r : ℕ} (d : Fin k → ℕ) (w : Fin r → ℂ) (z : Fin r → Fin k → ℂ)
    (t : Fin k → ℂ) (i : Fin k) : Matrix (Fin (2 ^ (k - 1))) (Fin (2 ^ (k - 1))) ℂ :=
  fun u v => ∑ l, antiNode d w z t i l (otherEquiv i u) (otherEquiv i v) * z l i ^ (d i + 1) / (t i + z l i)

private theorem eval_antiNumerator {k r : ℕ} (d : Fin k → ℕ) (w : Fin r → ℂ) (z : Fin r → Fin k → ℂ)
    (t : Fin k → ℂ) (ht : ∀ i l, t i + z l i ≠ 0) (i : Fin k) :
    (eval t).mapMatrix (antiNumerator d w z i) = (∏ l, (t i + z l i)) • antiMatrix d w z t i := by
  apply Matrix.ext
  intro u v
  change eval t (antiNumerator d w z i u v) = (∏ l, (t i + z l i)) * antiMatrix d w z t i u v
  simp only [antiNumerator, antiMatrix, antiNode, otherPolynomial, chartPoly_eval, map_sum,
    map_mul, map_prod, map_pow, denominator, map_add, eval_C, eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  field_simp [ht i l]

private theorem denominator_ne_zero {k r : ℕ} (z : Fin r → Fin k → ℂ) (i : Fin k) (l : Fin r) :
    denominator z i l ≠ 0 := by
  intro hz
  have h := congrArg (eval (fun _ => 1 - z l i)) hz
  simp [denominator] at h

/-- A single finite chart works for all of the basic and added blocks. -/
theorem exists_admissible_chart {k r : ℕ} {d : Fin k → ℕ} {γ : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ}
    (hd : ∀ j, 2 ≤ d j) (hm : MomentRule d γ w z) :
    ∃ t : Fin k → ℂ, (∀ i, t i ≠ 0) ∧ (∀ i l, t i + z l i ≠ 0) ∧
      (∀ i, (antiMatrix d w z t i).det ≠ 0) := by
  let p : ChartRing k :=
    (∏ i, X i) * (∏ i, ∏ l, denominator z i l) * ∏ i, (antiNumerator d w z i).det
  have hp : p ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i)
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
        Finset.prod_ne_zero_iff.mpr (fun l _ => denominator_ne_zero z i l))
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => antiNumerator_det_ne_zero hd hm i)
  obtain ⟨t, ht⟩ := TR29.exists_evaluation_ne_zero hp
  simp only [p, map_mul, map_prod, eval_X, denominator, map_add, eval_C, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at ht
  refine ⟨t, ht.1.1, ht.1.2, fun i hz => ?_⟩
  apply ht.2 i
  rw [RingHom.map_det, eval_antiNumerator d w z t ht.1.2 i, Matrix.det_smul, hz, mul_zero]

end NLA.TR29

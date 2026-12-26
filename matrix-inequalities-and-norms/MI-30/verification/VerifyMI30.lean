import wishart.verified.core05

open MeasureTheory WishartVerification
open scoped BigOperators Matrix

namespace MI30

/-- The determinant of the principal submatrix indexed by the indicated block. -/
noncomputable def blockPower {p d : ℕ} (P : PrincipalPartition p d)
    (ν : Fin d → ℝ) (i : Fin d) (X : SymmetricMatrix p) : ℝ :=
  (((X : Matrix (Fin p) (Fin p) ℝ).submatrix
    (fun a : P.block i => (a : Fin p)) (fun a : P.block i => (a : Fin p))).det) ^ ν i

/-- The MI-30 inequality and finiteness of every displayed expectation. -/
theorem inequality {p d : ℕ} (hp : 0 < p) (hd : 0 < d)
    (α : ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ) (P : PrincipalPartition p d)
    (ν : Fin d → ℝ) (hα : (p : ℝ) - 1 < α) (hSigma : Sigma.PosDef)
    (hν : ∀ i, 0 ≤ ν i) :
    let μ := TauCeti.Probability.nonsingularWishartMeasure α Sigma
    Integrable (fun X => ∏ i : Fin d, blockPower P ν i X) μ ∧
    (∀ i, Integrable (blockPower P ν i) μ) ∧
    (∏ i : Fin d, ∫ X, blockPower P ν i X ∂μ) ≤
      ∫ X, (∏ i : Fin d, blockPower P ν i X) ∂μ := by
  dsimp only
  have h := theorem_1_1 p d α Sigma P ν hp hd hα hSigma hν
  refine ⟨?_, ?_, ?_⟩
  · exact h.1 Finset.univ
  · intro i
    have hfactor : principalMomentIntegrand P ν {i} = blockPower P ν i := by
      funext X
      simp only [principalMomentIntegrand, principalMinor, blockPower, Finset.prod_singleton]
    rw [← hfactor]
    exact h.1 {i}
  · have hsplit := h.2.1 ⟨0, hd⟩
    simpa only [principalMoment, principalMomentIntegrand, principalMinor,
      blockPower, Finset.prod_singleton] using hsplit.2.trans hsplit.1

end MI30

#print axioms WishartVerification.theorem_1_1
#print axioms MI30.inequality

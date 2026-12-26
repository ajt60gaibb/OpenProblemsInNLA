import NLA.NR02.WedgeVertices
import NLA.NR02.MultiWedgeRank

/-! Pass from the genuine wedge slack matrices to the padded endpoint matrices.
The only repeated columns occur when distinct selectors give the same vertex. -/

namespace NLA.NR02

/-- The rows retained from the original slack matrix before adding the endpoint rows. -/
def retainedSlackMatrix {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) : Matrix ↥(Oᶜ) (Fin cols) ℝ :=
  fun i c => slackMatrix P V i.1 c

/-- The slack of each facet which will be replaced by two wedge rows. -/
def omittedSlack {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) : O → Fin cols → ℝ :=
  fun i c => slackMatrix P V i.1 c

private theorem wedgeSlack_submatrix {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) :
    (slackMatrix (wedgeHalfspaces P O) (wedgeVertices P V O)).submatrix
        (Fintype.equivFin (WedgeRows O)) (wedgeEndpointIndex P V O) =
      multiWedgeMatrix (retainedSlackMatrix P V O) (omittedSlack P V O) := by
  ext r c
  exact wedgeSlack_apply P V O r c

/-- The genuine full wedge slack rank equals the rank of the padded endpoint matrix. -/
theorem nonnegativeRank_wedgeSlack {d rows cols : ℕ} {P : Halfspaces d rows}
    {V : Fin cols → Fin d → ℝ} (hP : IsFullPresentation P V) (O : Finset (Fin rows)) :
    nonnegativeRank (slackMatrix (wedgeHalfspaces P O) (wedgeVertices P V O)) =
      nonnegativeRank (multiWedgeMatrix (retainedSlackMatrix P V O) (omittedSlack P V O)) := by
  have h := nonnegativeRank_submatrix_of_surjective
    (slackMatrix_nonneg (isFullPresentation_wedge hP O))
    (Fintype.equivFin (WedgeRows O)).surjective (wedgeEndpointIndex_surjective P V O)
  rw [wedgeSlack_submatrix P V O] at h
  exact h.symm

/-- The same two surjective maps, factor by factor, preserve the rank of the full
stack for the Cartesian square. -/
theorem nonnegativeRank_stack_wedgeSlack {d rows cols : ℕ} {P : Halfspaces d rows}
    {V : Fin cols → Fin d → ℝ} (hP : IsFullPresentation P V) (O : Finset (Fin rows)) :
    let A := slackMatrix (wedgeHalfspaces P O) (wedgeVertices P V O)
    let B := multiWedgeMatrix (retainedSlackMatrix P V O) (omittedSlack P V O)
    nonnegativeRank (stack A A) = nonnegativeRank (stack B B) := by
  let A := slackMatrix (wedgeHalfspaces P O) (wedgeVertices P V O)
  let B := multiWedgeMatrix (retainedSlackMatrix P V O) (omittedSlack P V O)
  let r := Fintype.equivFin (WedgeRows O)
  let c := wedgeEndpointIndex P V O
  have hA : ∀ i j, 0 ≤ A i j := slackMatrix_nonneg (isFullPresentation_wedge hP O)
  have hstack : ∀ i j, 0 ≤ stack A A i j := by
    rintro (i | i) j <;> exact hA _ _
  have hr : Function.Surjective (Sum.map r r) :=
    r.surjective.sumMap r.surjective
  have hc₀ := wedgeEndpointIndex_surjective P V O
  have hc : Function.Surjective (Prod.map c c) := hc₀.prodMap hc₀
  have he : (stack A A).submatrix (Sum.map r r) (Prod.map c c) = stack B B := by
    ext i j
    rcases i with i | i
    · exact wedgeSlack_apply P V O i j.1
    · exact wedgeSlack_apply P V O i j.2
  have h := nonnegativeRank_submatrix_of_surjective hstack hr hc
  rw [he] at h
  exact h.symm

end NLA.NR02

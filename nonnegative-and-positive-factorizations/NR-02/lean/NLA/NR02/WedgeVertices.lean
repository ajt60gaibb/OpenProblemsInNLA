import NLA.NR02.WedgePresentation

/-! Deduplicated wedge vertices and exact slack entries for every endpoint choice. -/

namespace NLA.NR02

open Set

noncomputable section

/-- A lift of a base point with the specified endpoint in each added interval. -/
def wedgeEndpoint {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows))
    (x : Fin d → ℝ) (b : O → Bool) : Fin (d + Fintype.card O) → ℝ :=
  (wedgeChart d O).symm (x, fun i => if b i then P.slack i.1 x else 0)

/-- Deduplicate choices at zero-length intervals to obtain the true vertex set. -/
def wedgeVertexFinset {d rows cols : ℕ} (P : Halfspaces d rows) (V : Fin cols → Fin d → ℝ)
    (O : Finset (Fin rows)) : Finset (Fin (d + Fintype.card O) → ℝ) := by
  classical
  exact (Finset.univ : Finset (Fin cols × (O → Bool))).image
    (fun cb => wedgeEndpoint P O (V cb.1) cb.2)

private def wedgeVertexEquiv {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) :
    ↥(wedgeVertexFinset P V O) ≃ Fin (wedgeVertexFinset P V O).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

def wedgeVertices {d rows cols : ℕ} (P : Halfspaces d rows) (V : Fin cols → Fin d → ℝ)
    (O : Finset (Fin rows)) :
    Fin (wedgeVertexFinset P V O).card → Fin (d + Fintype.card O) → ℝ :=
  fun c => ((wedgeVertexEquiv P V O).symm c).1

theorem wedgeVertices_injective {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) :
    Function.Injective (wedgeVertices P V O) :=
  Subtype.val_injective.comp (wedgeVertexEquiv P V O).symm.injective

theorem range_wedgeVertices {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) :
    range (wedgeVertices P V O) = ↑(wedgeVertexFinset P V O) := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact ((wedgeVertexEquiv P V O).symm c).2
  · intro hx
    exact ⟨wedgeVertexEquiv P V O ⟨x, hx⟩, by simp [wedgeVertices]⟩

private theorem mem_wedgeVertexFinset {d rows cols : ℕ} {P : Halfspaces d rows}
    {V : Fin cols → Fin d → ℝ} (hP : IsFullPresentation P V) (O : Finset (Fin rows))
    (x : Fin (d + Fintype.card O) → ℝ) :
    x ∈ wedgeVertexFinset P V O ↔ x ∈ (wedgeHalfspaces P O).feasibleSet.extremePoints ℝ := by
  classical
  have hSet : (wedgeHalfspaces P O).feasibleSet = (wedgeChart d O).symm '' wedgeSet P O := by
    rw [wedgeHalfspaces_feasibleSet]
    exact ((wedgeChart d O).symm.toEquiv.image_eq_preimage_symm _).symm
  rw [hSet, ← image_extremePoints (wedgeChart d O).symm]
  unfold wedgeVertexFinset
  constructor
  · intro hx
    obtain ⟨⟨c, b⟩, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨(V c, fun i => if b i then P.slack i.1 (V c) else 0), ?_, rfl⟩
    apply mem_wedge_extremePoints.mpr
    refine ⟨hP.2.2.2.2 ▸ mem_range_self c, fun i => ?_⟩
    cases hb : b i <;> simp [hb]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hbase, hend⟩ := mem_wedge_extremePoints.mp hw
    have hbase' : w.1 ∈ range V := hP.2.2.2.2.symm ▸ hbase
    obtain ⟨c, hc⟩ := hbase'
    let b (i : O) : Bool := if w.2 i = 0 then false else true
    refine Finset.mem_image.mpr ⟨(c, b), Finset.mem_univ _, ?_⟩
    unfold wedgeEndpoint
    congr 1
    refine Prod.ext hc (funext fun i => ?_)
    change (if b i then P.slack i.1 (V c) else 0) = w.2 i
    rw [hc]
    by_cases hi : w.2 i = 0
    · simp [b, hi]
    · simpa [b, hi] using ((hend i).resolve_left hi).symm

/-- Simultaneous wedges of a full presentation again give a full presentation. -/
theorem isFullPresentation_wedge {d rows cols : ℕ} {P : Halfspaces d rows}
    {V : Fin cols → Fin d → ℝ} (hP : IsFullPresentation P V) (O : Finset (Fin rows)) :
    IsFullPresentation (wedgeHalfspaces P O) (wedgeVertices P V O) := by
  refine ⟨wedgeHalfspaces_interior_nonempty hP.1 hP.2.2.1 O,
    wedgeHalfspaces_compact hP.2.1 O, wedgeHalfspaces_irredundant hP.1 hP.2.2.1 O,
    wedgeVertices_injective P V O, ?_⟩
  rw [range_wedgeVertices]
  exact Set.ext (fun x => mem_wedgeVertexFinset hP O x)

/-- The index in the actual vertex enumeration of any possibly repeated endpoint choice. -/
def wedgeEndpointIndex {d rows cols : ℕ} (P : Halfspaces d rows) (V : Fin cols → Fin d → ℝ)
    (O : Finset (Fin rows)) :
    Fin cols × (O → Bool) → Fin (wedgeVertexFinset P V O).card :=
  fun cb => wedgeVertexEquiv P V O
    ⟨wedgeEndpoint P O (V cb.1) cb.2, by
      classical
      exact Finset.mem_image.mpr ⟨cb, Finset.mem_univ _, rfl⟩⟩

theorem wedgeEndpointIndex_surjective {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) :
    Function.Surjective (wedgeEndpointIndex P V O) := by
  classical
  intro c
  obtain ⟨x, rfl⟩ := (wedgeVertexEquiv P V O).surjective c
  obtain ⟨cb, _, hcb⟩ := Finset.mem_image.mp x.2
  exact ⟨cb, congrArg (wedgeVertexEquiv P V O) (Subtype.ext hcb)⟩

theorem wedgeVertices_endpoint {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) (c : Fin cols × (O → Bool)) :
    wedgeVertices P V O (wedgeEndpointIndex P V O c) =
      wedgeEndpoint P O (V c.1) c.2 := by
  simp [wedgeVertices, wedgeEndpointIndex]

/-- The full wedge slack matrix evaluated at a padded endpoint choice has its
original retained row or exactly the corresponding pair of endpoint slacks. -/
theorem wedgeSlack_apply {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (O : Finset (Fin rows)) (r : WedgeRows O)
    (c : Fin cols × (O → Bool)) :
    slackMatrix (wedgeHalfspaces P O) (wedgeVertices P V O)
      (Fintype.equivFin (WedgeRows O) r) (wedgeEndpointIndex P V O c) =
    Sum.elim (fun i : ↥(Oᶜ) => slackMatrix P V i.1 c.1)
      (fun i : O × Bool => if i.2 = c.2 i.1 then slackMatrix P V i.1.1 c.1 else 0) r := by
  rw [slackMatrix_apply_slack, Halfspaces.slack, wedgeHalfspaces_bound,
    wedgeHalfspaces_row, wedgeVertices_endpoint]
  rw [wedgeEndpoint, ContinuousLinearEquiv.apply_symm_apply]
  rcases r with i | ⟨i, t⟩
  · rfl
  · cases t <;> cases hc : c.2 i <;>
      simp [hc, wedgeRowBound, wedgeRowValue, slackMatrix_apply_slack, Halfspaces.slack]

end

end NLA.NR02

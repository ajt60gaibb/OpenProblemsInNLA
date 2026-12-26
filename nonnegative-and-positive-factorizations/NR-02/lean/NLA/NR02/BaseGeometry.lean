import NLA.NR02.BasePresentation

namespace NLA.NR02.LiuBase

open scoped BigOperators
open LiuGraph Set

private theorem gamma_bounds (a b : Label) : 0 ≤ (gamma a b : ℝ) ∧ (gamma a b : ℝ) ≤ 1 := by
  rcases gamma_mem a b with h | h <;> norm_num [h]

private theorem fullSlack_gauge (L : ℝ) (o : Option Pair) (y : Vertex → ℝ) :
    fullSlack L o (gauge y) = fullSlack L o y := by
  cases o
  · simp [fullSlack, sum_gauge]
  · exact rowPair_gauge _ _

private theorem fullSlack_const (L q : ℝ) :
    fullSlack L none (fun _ : Vertex => q) = L - 12 * q := by
  simp [fullSlack, Vertex]

private theorem constant_pair_pos (L q : ℝ) (hq : 0 < q) (a : Pair) :
    0 < fullSlack L (some a) (fun _ : Vertex => q) := by
  change 0 < q + q + (gamma a.1.1 a.2.1 : ℝ)
  linarith only [hq, (gamma_bounds a.1.1 a.2.1).1]

private def deletePair (a : Pair) (v : Vertex) : ℝ :=
  if v = evenNode a.1 ∨ v = oddNode a.2 then -1 else 2

private theorem deletePair_even (a : Pair) (s : Side) :
    deletePair a (evenNode s) = if s = a.1 then -1 else 2 := by
  simp [deletePair, evenNode_inj.eq_iff, even_odd_ne]

private theorem deletePair_odd (a : Pair) (s : Side) :
    deletePair a (oddNode s) = if s = a.2 then -1 else 2 := by
  simp [deletePair, oddNode_inj.eq_iff, (even_odd_ne a.1 s).symm]

private theorem deletePair_other {L : ℝ} (hL : 24 < L) (a : Pair) (o : Option Pair)
    (hne : o ≠ some a) : 0 ≤ fullSlack L o (deletePair a) := by
  cases o with
  | none =>
    have hp : (∑ v : Vertex, deletePair a v) ≤ ∑ _v : Vertex, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      unfold deletePair
      split <;> norm_num
    have h24 : (∑ _v : Vertex, (2 : ℝ)) = 24 := by norm_num [Vertex]
    exact sub_nonneg.mpr ((hp.trans_eq h24).trans hL.le)
  | some b =>
    change 0 ≤ deletePair a (evenNode b.1) + deletePair a (oddNode b.2) + (gamma b.1.1 b.2.1 : ℝ)
    rw [deletePair_even, deletePair_odd]
    by_cases h₁ : b.1 = a.1 <;> by_cases h₂ : b.2 = a.2 <;> simp only [h₁, h₂, if_true, if_false]
    · exact (hne (congrArg some (Prod.ext h₁ h₂))).elim
    · exact add_nonneg (by norm_num) (gamma_bounds a.1.1 b.2.1).1
    · exact add_nonneg (by norm_num) (gamma_bounds b.1.1 a.2.1).1
    · exact add_nonneg (by norm_num) (gamma_bounds b.1.1 b.2.1).1

private theorem deletePair_selected (L : ℝ) (a : Pair) :
    fullSlack L (some a) (deletePair a) < 0 := by
  change deletePair a (evenNode a.1) + deletePair a (oddNode a.2) + (gamma a.1.1 a.2.1 : ℝ) < 0
  simp only [deletePair_even, deletePair_odd, if_true]
  linarith only [(gamma_bounds a.1.1 a.2.1).2]

private theorem slack_witness {L : ℝ} (hL : 24 < L) (o : Option Pair) :
    ∃ y : Vertex → ℝ, (∀ r ≠ o, 0 ≤ fullSlack L r y) ∧ fullSlack L o y < 0 := by
  cases o with
  | none =>
    refine ⟨fun _ => L+1, ?_, ?_⟩
    · rintro (_ | r) hr
      · exact (hr rfl).elim
      · exact (constant_pair_pos L (L+1) (by linarith only [hL]) r).le
    · rw [fullSlack_const]
      linarith only [hL]
  | some a =>
    exact ⟨deletePair a, fun r hr => deletePair_other hL a r hr, deletePair_selected L a⟩

theorem base_irredundant {L : ℝ} (hL : 24 < L) : (base L).IsIrredundant := by
  intro i
  obtain ⟨o, rfl⟩ := rowEquiv.surjective i
  obtain ⟨y, hy, hy'⟩ := slack_witness hL o
  let x := drop (gauge y)
  have he : lift x = gauge y := lift_drop_of_gauge (gauge_at y)
  refine ⟨x, ?_, ?_⟩
  · intro j hj
    obtain ⟨r, rfl⟩ := rowEquiv.surjective j
    apply sub_nonneg.mp
    rw [base_slack, he, fullSlack_gauge]
    exact hy r (fun h => hj (congrArg rowEquiv h))
  · apply sub_neg.mp
    rw [base_slack, he, fullSlack_gauge]
    exact hy'

private theorem cont_row_eval (P : Halfspaces 11 37) (i : Fin 37) :
    Continuous (fun x : Fin 11 → ℝ => ∑ j, P.normal i j * x j) := by
  fun_prop

theorem base_interior {L : ℝ} (hL : 24 < L) : (interior (base L).feasibleSet).Nonempty := by
  let U : Set (Fin 11 → ℝ) := ⋂ i : Fin 37, {x | ∑ j, (base L).normal i j * x j < (base L).bound i}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt (cont_row_eval _ _) continuous_const
  have hsub : U ⊆ (base L).feasibleSet := by
    intro x hx i
    exact ((Set.mem_iInter.mp hx) i).le
  let x := drop (gauge (fun _ => 1))
  have he : lift x = gauge (fun _ => 1) := lift_drop_of_gauge (gauge_at _)
  refine ⟨x, interior_maximal hsub hU (Set.mem_iInter.mpr ?_)⟩
  intro i
  obtain ⟨o, rfl⟩ := rowEquiv.surjective i
  change (∑ j, (base L).normal (rowEquiv o) j * x j) < (base L).bound (rowEquiv o)
  apply sub_pos.mp
  rw [base_slack, he, fullSlack_gauge]
  cases o with
  | none => rw [fullSlack_const]; linarith only [hL]
  | some q => exact constant_pair_pos _ _ zero_lt_one q

/-- Liu's exact eleven-dimensional base, with all facets and all vertices,
and the twenty-four graph rows identified in its full slack matrix. -/
theorem exists_base (L : ℝ) (hL : 24 < L) :
    ∃ (P : Halfspaces 11 37) (V : Fin 39 → Fin 11 → ℝ),
      ∃ (rows : LiuGraph.Edge ↪ Fin 37) (cols : LiuGraph.Column ≃ Fin 39),
        IsFullPresentation P V ∧
        ∀ e c, slackMatrix P V (rows e) (cols c) = LiuGraph.matrix L e c := by
  refine ⟨base L, vertices L, edgeRows, colEquiv,
    ⟨base_interior hL, base_compact (by linarith only [hL]), base_irredundant hL,
      vertices_inj (by linarith only [hL]), vertices_range (by linarith only [hL])⟩,
    base_graph_slack L⟩

end NLA.NR02.LiuBase

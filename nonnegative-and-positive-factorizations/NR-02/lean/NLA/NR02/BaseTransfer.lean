import NLA.NR02.GraphLower
import NLA.NR02.WedgeSlackRank

namespace NLA.NR02

/-- Rows omitted from the given embedded list of coordinate facets. -/
def omittedRows {m : ℕ} (rows : LiuGraph.Edge ↪ Fin m) : Finset (Fin m) :=
  (Finset.univ.image rows)ᶜ

/-- The retained row type indexes exactly the image of the coordinate facets. -/
noncomputable def retainedRowsEquiv {m : ℕ} (rows : LiuGraph.Edge ↪ Fin m) :
    LiuGraph.Edge ≃ ↥((omittedRows rows)ᶜ) := by
  classical
  let f (e : LiuGraph.Edge) : ↥((omittedRows rows)ᶜ) :=
    ⟨rows e, by simpa only [omittedRows, compl_compl] using Finset.mem_image_of_mem rows (Finset.mem_univ e)⟩
  refine Equiv.ofBijective f ⟨fun a b hab ↦ rows.injective (congrArg Subtype.val hab), ?_⟩
  intro i
  have hi : i.val ∈ Finset.univ.image rows := by simpa only [omittedRows, compl_compl] using i.property
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp hi
  exact ⟨e, Subtype.ext he⟩

@[simp] theorem retainedRowsEquiv_val {m : ℕ} (rows : LiuGraph.Edge ↪ Fin m) (i : LiuGraph.Edge) :
    (retainedRowsEquiv rows i).val = rows i := rfl

theorem retainedSlack_ranks {d m n : ℕ} {P : Halfspaces d m} {V : Fin n → Fin d → ℝ}
    (hP : IsFullPresentation P V) {L : ℝ} (rows : LiuGraph.Edge ↪ Fin m)
    (cols : LiuGraph.Column ≃ Fin n)
    (hentries : ∀ i c, slackMatrix P V (rows i) (cols c) = LiuGraph.matrix L i c) :
    let X := retainedSlackMatrix P V (omittedRows rows)
    nonnegativeRank X = nonnegativeRank (LiuGraph.matrix L) ∧
      nonnegativeRank (stack X X) = nonnegativeRank (stack (LiuGraph.matrix L) (LiuGraph.matrix L)) := by
  let X := retainedSlackMatrix P V (omittedRows rows)
  let re := retainedRowsEquiv rows
  have hX (i c) : 0 ≤ X i c := slackMatrix_nonneg hP i.val c
  have heq : X.submatrix re cols = LiuGraph.matrix L := by
    ext i c
    simpa [Matrix.submatrix_apply, re, X, retainedSlackMatrix] using hentries i c
  constructor
  · have hrank := nonnegativeRank_submatrix_of_surjective hX re.surjective cols.surjective
    rw [heq] at hrank
    exact hrank.symm
  · have hnonneg : ∀ i c, 0 ≤ stack X X i c := by rintro (i | i) c <;> exact hX _ _
    have hstack : (stack X X).submatrix (Equiv.sumCongr re re) (Equiv.prodCongr cols cols) =
        stack (LiuGraph.matrix L) (LiuGraph.matrix L) := by
      ext i c
      rcases i with i | i
      · exact congrFun (congrFun heq i) c.1
      · exact congrFun (congrFun heq i) c.2
    have hrank := nonnegativeRank_submatrix_of_surjective hnonneg
      (Equiv.sumCongr re re).surjective (Equiv.prodCongr cols cols).surjective
    rw [hstack] at hrank
    exact hrank.symm

/-- A full base presentation with the selected graph ranks yields the full-slack
counterexample by simultaneously wedging over the other rows. -/
theorem target_of_base {d m n : ℕ} {P : Halfspaces d m} {V : Fin n → Fin d → ℝ}
    (hd : 0 < d) (hP : IsFullPresentation P V) {L : ℝ} (rows : LiuGraph.Edge ↪ Fin m)
    (cols : LiuGraph.Column ≃ Fin n)
    (hentries : ∀ i c, slackMatrix P V (rows i) (cols c) = LiuGraph.matrix L i c)
    (hsolo : nonnegativeRank (LiuGraph.matrix L) = 14)
    (hpair : nonnegativeRank (stack (LiuGraph.matrix L) (LiuGraph.matrix L)) = 27) : Target := by
  classical
  let O := omittedRows rows
  let X := retainedSlackMatrix P V O
  let σ := omittedSlack P V O
  let W := wedgeHalfspaces P O
  let Z := wedgeVertices P V O
  let S := slackMatrix W Z
  have hX : ∀ i c, 0 ≤ X i c := fun i c ↦ slackMatrix_nonneg hP i.val c
  have hσ : ∀ a c, 0 ≤ σ a c := fun a c ↦ slackMatrix_nonneg hP a.val c
  have hpos : ∀ a, ∃ c, 0 < σ a c := fun a ↦ slackMatrix_exists_pos hP a.val
  have hzero : ∀ i, ∃ c, X i c = 0 := fun i ↦ slackMatrix_exists_zero hP i.val
  have hcompat : ∀ i a, ∃ c, X i c = 0 ∧ 0 < σ a c := by
    intro i a
    apply slackMatrix_exists_zero_pos hP
    intro he
    exact (Finset.mem_compl.mp i.property) (he.symm ▸ a.property)
  obtain ⟨hr, hstack⟩ := retainedSlack_ranks hP rows cols hentries
  change nonnegativeRank X = _ at hr
  change nonnegativeRank (stack X X) = _ at hstack
  have hS : nonnegativeRank S = 14 + 2 * Fintype.card O := by
    rw [nonnegativeRank_wedgeSlack hP O, nonnegativeRank_multiWedgeMatrix hX hσ hpos hcompat, hr, hsolo]
  have hSS : nonnegativeRank (stack S S) = 27 + 4 * Fintype.card O := by
    rw [nonnegativeRank_stack_wedgeSlack hP O,
      nonnegativeRank_stack_multiWedgeMatrix hX hσ hpos hzero hcompat, hstack, hpair]
  have hdim : 0 < d + Fintype.card O := by omega
  have hW : IsFullPresentation W Z := isFullPresentation_wedge hP O
  refine ⟨_, _, _, _, _, _, W, W, Z, Z, hdim, hdim, hW, hW, ?_⟩
  change nonnegativeRank (stack S S) < nonnegativeRank S + nonnegativeRank S
  rw [hSS, hS]
  omega

end NLA.NR02

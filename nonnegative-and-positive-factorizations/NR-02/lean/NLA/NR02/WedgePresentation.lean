import NLA.NR02.WedgeLift

/-! A finite full-dimensional halfspace description of simultaneous facet wedges. -/

namespace NLA.NR02

open Set

noncomputable section

/-- One row for each retained facet and two rows for each wedged facet. -/
abbrev WedgeRows {rows : ℕ} (O : Finset (Fin rows)) := ↥(Oᶜ) ⊕ (O × Bool)

private def wedgeCoordinates {rows : ℕ} (d : ℕ) (O : Finset (Fin rows)) :
    Fin (d + Fintype.card O) ≃ Fin d ⊕ O :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin O).symm)

/-- Split finite ambient coordinates into base and added coordinates. -/
def wedgeChart {rows : ℕ} (d : ℕ) (O : Finset (Fin rows)) :
    (Fin (d + Fintype.card O) → ℝ) ≃L[ℝ] (Fin d → ℝ) × (O → ℝ) where
  toFun x := (fun j => x ((wedgeCoordinates d O).symm (.inl j)),
    fun j => x ((wedgeCoordinates d O).symm (.inr j)))
  invFun w j := Sum.elim w.1 w.2 (wedgeCoordinates d O j)
  left_inv x := by
    funext j
    change Sum.elim (fun i => x ((wedgeCoordinates d O).symm (.inl i)))
      (fun i => x ((wedgeCoordinates d O).symm (.inr i))) (wedgeCoordinates d O j) = x j
    rcases h : wedgeCoordinates d O j with i | i
    · rw [Sum.elim_inl, ← h, Equiv.symm_apply_apply]
    · rw [Sum.elim_inr, ← h, Equiv.symm_apply_apply]
  right_inv w := by
    apply Prod.ext <;> funext j <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro j
    rcases wedgeCoordinates d O j with i | i
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd

/-- In abstract coordinates, true is the lower row whose slack is the new coordinate. -/
def wedgeRowValue {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows)) :
    WedgeRows O → ((Fin d → ℝ) × (O → ℝ)) → ℝ
  | .inl i, w => P.rowFunctional i.1 w.1
  | .inr (i, false), w => P.rowFunctional i.1 w.1 + w.2 i
  | .inr (i, true), w => -w.2 i

def wedgeRowBound {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows)) :
    WedgeRows O → ℝ
  | .inl i => P.bound i.1
  | .inr (i, false) => P.bound i.1
  | .inr (_, true) => 0

private def wedgeRowNormal {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows)) :
    WedgeRows O → Fin d ⊕ O → ℝ
  | .inl i, .inl j => P.normal i.1 j
  | .inr (i, false), .inl j => P.normal i.1 j
  | .inr (i, b), .inr j => if i = j then (if b then -1 else 1) else 0
  | _, _ => 0

/-- Irredundant halfspaces for the wedge, indexed by finite coordinate types. -/
def wedgeHalfspaces {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows)) :
    Halfspaces (d + Fintype.card O) (Fintype.card (WedgeRows O)) where
  normal i j := wedgeRowNormal P O ((Fintype.equivFin (WedgeRows O)).symm i)
    (wedgeCoordinates d O j)
  bound i := wedgeRowBound P O ((Fintype.equivFin (WedgeRows O)).symm i)

theorem wedgeHalfspaces_row {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows))
    (i : WedgeRows O) (x : Fin (d + Fintype.card O) → ℝ) :
    (wedgeHalfspaces P O).rowFunctional (Fintype.equivFin (WedgeRows O) i) x =
      wedgeRowValue P O i (wedgeChart d O x) := by
  rw [Halfspaces.rowFunctional_apply]
  change (∑ j, wedgeRowNormal _ _ ((Fintype.equivFin (WedgeRows O)).symm
    (Fintype.equivFin (WedgeRows O) i)) (wedgeCoordinates d O j) * x j) = _
  rw [Equiv.symm_apply_apply, ← (wedgeCoordinates d O).symm.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.apply_symm_apply]
  cases i with
  | inl i => simp [wedgeRowNormal, wedgeRowValue, wedgeChart, Halfspaces.rowFunctional_apply]
  | inr i =>
    obtain ⟨i, b⟩ := i
    cases b <;> simp [wedgeRowNormal, wedgeRowValue, wedgeChart,
      Halfspaces.rowFunctional_apply, ite_mul, Finset.sum_ite_eq]

theorem wedgeHalfspaces_bound {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows))
    (i : WedgeRows O) :
    (wedgeHalfspaces P O).bound (Fintype.equivFin (WedgeRows O) i) = wedgeRowBound P O i := by
  simp [wedgeHalfspaces]

/-- The displayed rows imply every original halfspace, even the omitted ones. -/
theorem mem_wedgeSet_iff_rows {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows))
    (w : (Fin d → ℝ) × (O → ℝ)) :
    w ∈ wedgeSet P O ↔ ∀ i : WedgeRows O, wedgeRowValue P O i w ≤ wedgeRowBound P O i := by
  constructor
  · intro hw i
    rcases i with i | ⟨i, b⟩
    · exact hw.1 i.1
    · cases b
      · have h := (hw.2 i).2
        dsimp [wedgeRowValue, wedgeRowBound, Halfspaces.slack] at *
        linarith
      · exact neg_nonpos.mpr (hw.2 i).1
  · intro h
    have hboxes (i : O) : 0 ≤ w.2 i ∧ w.2 i ≤ P.slack i.1 w.1 := by
      have ht := h (.inr (i, true))
      have hf := h (.inr (i, false))
      dsimp [wedgeRowValue, wedgeRowBound, Halfspaces.slack] at *
      constructor <;> linarith
    refine ⟨fun i => ?_, hboxes⟩
    change P.rowFunctional i w.1 ≤ P.bound i
    by_cases hi : i ∈ O
    · obtain ⟨hl, hu⟩ := hboxes ⟨i, hi⟩
      dsimp [Halfspaces.slack] at hu
      linarith
    · exact h (.inl ⟨i, Finset.mem_compl.mpr hi⟩)

theorem wedgeHalfspaces_feasibleSet {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows)) :
    (wedgeHalfspaces P O).feasibleSet = wedgeChart d O ⁻¹' wedgeSet P O := by
  ext x
  rw [mem_preimage, mem_wedgeSet_iff_rows]
  constructor
  · intro hx i
    rw [← wedgeHalfspaces_row P O i x, ← wedgeHalfspaces_bound P O i]
    exact hx _
  · intro hx i
    obtain ⟨j, rfl⟩ := (Fintype.equivFin (WedgeRows O)).surjective i
    change (wedgeHalfspaces P O).rowFunctional _ x ≤ _
    rw [wedgeHalfspaces_row P O j x, wedgeHalfspaces_bound P O j]
    exact hx j

theorem wedgeHalfspaces_interior_nonempty {d rows : ℕ} {P : Halfspaces d rows}
    (hP : (interior P.feasibleSet).Nonempty) (hirr : P.IsIrredundant) (O : Finset (Fin rows)) :
    (interior (wedgeHalfspaces P O).feasibleSet).Nonempty := by
  rw [wedgeHalfspaces_feasibleSet]
  change (interior ((wedgeChart d O).toHomeomorph ⁻¹' wedgeSet P O)).Nonempty
  rw [← (wedgeChart d O).toHomeomorph.preimage_interior]
  obtain ⟨x, hx⟩ := interior_wedgeSet_nonempty hP hirr O
  exact ⟨(wedgeChart d O).symm x, by simpa using hx⟩

theorem wedgeHalfspaces_compact {d rows : ℕ} {P : Halfspaces d rows}
    (hP : IsCompact P.feasibleSet) (O : Finset (Fin rows)) :
    IsCompact (wedgeHalfspaces P O).feasibleSet := by
  rw [wedgeHalfspaces_feasibleSet]
  have hEq : wedgeChart d O ⁻¹' wedgeSet P O = (wedgeChart d O).symm '' wedgeSet P O :=
    ((wedgeChart d O).symm.toEquiv.image_eq_preimage_symm _).symm
  rw [hEq]
  exact (isCompact_wedgeSet hP O).image (wedgeChart d O).symm.continuous

private theorem wedge_rows_irredundant {d rows : ℕ} {P : Halfspaces d rows}
    (hP : (interior P.feasibleSet).Nonempty) (hirr : P.IsIrredundant) (O : Finset (Fin rows))
    (r : WedgeRows O) :
    ∃ w, (∀ s ≠ r, wedgeRowValue P O s w ≤ wedgeRowBound P O s) ∧
      wedgeRowBound P O r < wedgeRowValue P O r w := by
  classical
  rcases r with i | ⟨i, b⟩
  · obtain ⟨x, _, hxi, hxs⟩ := P.facet_strict_point hP hirr i.1
    obtain ⟨y, hy, hyi⟩ := hirr i.1
    change P.bound i.1 < P.rowFunctional i.1 y at hyi
    let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hz (j : Fin rows) : P.rowFunctional j z =
        (P.rowFunctional j x + P.rowFunctional j y) / 2 := by
      simp only [z, map_add, map_smul, smul_eq_mul]
      ring
    have hstrict (j : Fin rows) (hji : j ≠ i.1) : P.rowFunctional j z < P.bound j := by
      have hyj : P.rowFunctional j y ≤ P.bound j := hy j hji
      rw [hz]
      linarith [hxs j hji]
    let w : (Fin d → ℝ) × (O → ℝ) := (z, fun j => P.slack j.1 z / 2)
    refine ⟨w, ?_, ?_⟩
    · intro s hs
      rcases s with j | ⟨j, t⟩
      · have hj : j.1 ≠ i.1 := fun h => hs (congrArg Sum.inl (Subtype.ext h))
        exact (hstrict j.1 hj).le
      · have hj : j.1 ≠ i.1 := fun h => (Finset.mem_compl.mp i.2) (h ▸ j.2)
        have hp := hstrict j.1 hj
        cases t <;> dsimp [w, wedgeRowValue, wedgeRowBound, Halfspaces.slack] <;> linarith
    · change P.bound i.1 < P.rowFunctional i.1 z
      rw [hz, hxi]
      linarith
  · obtain ⟨x, hx⟩ := hP
    have hstrict (j : Fin rows) := P.row_lt_of_interior hirr hx j
    let w : (Fin d → ℝ) × (O → ℝ) := (x, fun j =>
      if j = i then (if b then -1 else P.slack i.1 x + 1) else P.slack j.1 x / 2)
    refine ⟨w, ?_, ?_⟩
    · intro s hs
      rcases s with j | ⟨j, t⟩
      · exact (hstrict j.1).le
      · by_cases hji : j = i
        · subst j
          have htb : t ≠ b := fun h => hs (congrArg (fun c => Sum.inr (i, c)) h)
          have hi := hstrict i.1
          cases t <;> cases b <;> simp_all [w, wedgeRowValue, wedgeRowBound, Halfspaces.slack] <;>
            linarith [hstrict i.1]
        · have hj := hstrict j.1
          cases t <;> simp [w, wedgeRowValue, wedgeRowBound, Halfspaces.slack, hji] <;> linarith
    · cases b
      all_goals simp [w, wedgeRowValue, wedgeRowBound, Halfspaces.slack]
      all_goals linarith

theorem wedgeHalfspaces_irredundant {d rows : ℕ} {P : Halfspaces d rows}
    (hP : (interior P.feasibleSet).Nonempty) (hirr : P.IsIrredundant) (O : Finset (Fin rows)) :
    (wedgeHalfspaces P O).IsIrredundant := by
  let e := Fintype.equivFin (WedgeRows O)
  intro i
  obtain ⟨r, rfl⟩ := e.surjective i
  obtain ⟨w, hw, hr⟩ := wedge_rows_irredundant hP hirr O r
  let x := (wedgeChart d O).symm w
  refine ⟨x, ?_, ?_⟩
  · intro j hj
    obtain ⟨s, rfl⟩ := e.surjective j
    change (wedgeHalfspaces P O).rowFunctional (e s) x ≤ (wedgeHalfspaces P O).bound (e s)
    rw [wedgeHalfspaces_row P O s x, wedgeHalfspaces_bound P O s]
    simpa only [x, ContinuousLinearEquiv.apply_symm_apply] using
      hw s (fun hs => hj (congrArg e hs))
  · change (wedgeHalfspaces P O).bound (e r) < (wedgeHalfspaces P O).rowFunctional (e r) x
    rw [wedgeHalfspaces_row P O r x, wedgeHalfspaces_bound P O r]
    simpa only [x, ContinuousLinearEquiv.apply_symm_apply] using hr

end

end NLA.NR02

import Mathlib
import NLA.NR02.Definitions

/-! Facet and vertex witnesses for the wedge rank transfer. -/

namespace NLA.NR02

open Set

noncomputable section

/-- The linear functional defined by one normal of the halfspace presentation. -/
def Halfspaces.rowFunctional {d rows : ℕ} (P : Halfspaces d rows) (i : Fin rows) :
    StrongDual ℝ (Fin d → ℝ) :=
  let l : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun x := ∑ j, P.normal i j * x j
      map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' c x := by
        change (∑ j, P.normal i j * (c * x j)) = c * ∑ j, P.normal i j * x j
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  l.toContinuousLinearMap

theorem Halfspaces.rowFunctional_apply {d rows : ℕ} (P : Halfspaces d rows) (i : Fin rows)
    (x : Fin d → ℝ) : P.rowFunctional i x = ∑ j, P.normal i j * x j := rfl

/-- The slack function before evaluation on the enumerated vertices. -/
def Halfspaces.slack {d rows : ℕ} (P : Halfspaces d rows) (i : Fin rows)
    (x : Fin d → ℝ) : ℝ :=
  P.bound i - P.rowFunctional i x

theorem Halfspaces.mem_iff_slack_nonneg {d rows : ℕ} (P : Halfspaces d rows) (x : Fin d → ℝ) :
    x ∈ P.feasibleSet ↔ ∀ i, 0 ≤ P.slack i x := by
  simp [Halfspaces.feasibleSet, Halfspaces.slack, Halfspaces.rowFunctional_apply, sub_nonneg]

theorem slackMatrix_apply_slack {d rows cols : ℕ} (P : Halfspaces d rows)
    (V : Fin cols → Fin d → ℝ) (i : Fin rows) (c : Fin cols) :
    slackMatrix P V i c = P.slack i (V c) := rfl

private theorem row_le_of_feasible {d rows : ℕ} {P : Halfspaces d rows}
    {x : Fin d → ℝ} (hx : x ∈ P.feasibleSet) (i : Fin rows) :
    P.rowFunctional i x ≤ P.bound i :=
  hx i

/-- An interior point of an irredundant presentation is strict in every row. -/
theorem Halfspaces.row_lt_of_interior {d rows : ℕ} {P : Halfspaces d rows}
    (hirr : P.IsIrredundant) {u : Fin d → ℝ} (hu : u ∈ interior P.feasibleSet)
    (i : Fin rows) : P.rowFunctional i u < P.bound i := by
  have hle := row_le_of_feasible (interior_subset hu) i
  by_contra! hn
  have he := hle.antisymm hn
  obtain ⟨w, _, hw⟩ := hirr i
  change P.bound i < P.rowFunctional i w at hw
  let g (t : ℝ) : Fin d → ℝ := (1 - t) • u + t • w
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hopen : IsOpen (g ⁻¹' interior P.feasibleSet) := isOpen_interior.preimage hg
  have hz : (0 : ℝ) ∈ g ⁻¹' interior P.feasibleSet := by
    simpa [g] using hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hz
  let t : ℝ := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith
  have hgu : g t ∈ P.feasibleSet := interior_subset (hball htball)
  have hgt := row_le_of_feasible hgu i
  dsimp [g] at hgt
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he] at hgt
  have hinc := mul_pos ht (sub_pos.mpr hw)
  nlinarith

/-- A retained row can be made tight with all other rows strictly feasible. -/
theorem Halfspaces.facet_strict_point {d rows : ℕ} {P : Halfspaces d rows}
    (hn : (interior P.feasibleSet).Nonempty) (hirr : P.IsIrredundant) (i : Fin rows) :
    ∃ x ∈ P.feasibleSet, P.rowFunctional i x = P.bound i ∧
      ∀ j ≠ i, P.rowFunctional j x < P.bound j := by
  obtain ⟨u, hu⟩ := hn
  obtain ⟨w, hw, hwi⟩ := hirr i
  have hui := P.row_lt_of_interior hirr hu i
  change P.bound i < P.rowFunctional i w at hwi
  let D := P.rowFunctional i w - P.rowFunctional i u
  have hD : 0 < D := sub_pos.mpr (hui.trans hwi)
  let t := (P.bound i - P.rowFunctional i u) / D
  have ht : 0 < t := div_pos (sub_pos.mpr hui) hD
  have ht1 : t < 1 := (div_lt_one hD).mpr (sub_lt_sub_right hwi _)
  let x : Fin d → ℝ := (1 - t) • u + t • w
  have he : t * D = P.bound i - P.rowFunctional i u := div_mul_cancel₀ _ hD.ne'
  have hxi : P.rowFunctional i x = P.bound i := by
    change P.rowFunctional i ((1 - t) • u + t • w) = _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [D] at he
    nlinarith only [he]
  have hxs (j : Fin rows) (hji : j ≠ i) : P.rowFunctional j x < P.bound j := by
    have huj := P.row_lt_of_interior hirr hu j
    have hwj : P.rowFunctional j w ≤ P.bound j := hw j hji
    change P.rowFunctional j ((1 - t) • u + t • w) < _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have ha := mul_lt_mul_of_pos_left huj (sub_pos.mpr ht1)
    have hb := mul_le_mul_of_nonneg_left hwj ht.le
    linarith only [ha, hb]
  refine ⟨x, fun j => ?_, hxi, hxs⟩
  by_cases hj : j = i
  · exact (hj ▸ hxi).le
  · exact (hxs j hj).le

private theorem exists_extreme_le {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : IsCompact A) (l : StrongDual ℝ (Fin d → ℝ)) {x : Fin d → ℝ} (hx : x ∈ A) :
    ∃ v ∈ A.extremePoints ℝ, l v ≤ l x := by
  let f := -l
  let F := f.toExposed A
  have hF : IsExposed ℝ A F := fun _ => ⟨f, rfl⟩
  obtain ⟨y, hy, hm⟩ := hA.exists_isMaxOn ⟨x, hx⟩ f.continuous.continuousOn
  obtain ⟨v, hv⟩ := (hF.isCompact hA).extremePoints_nonempty ⟨y, hy, hm⟩
  refine ⟨v, hF.isExtreme.extremePoints_subset_extremePoints hv, ?_⟩
  have hvF : v ∈ F := extremePoints_subset hv
  have hxv := hvF.2 x hx
  simpa [f] using hxv

/-- Every row of a full presentation has strictly positive slack at some vertex. -/
theorem slackMatrix_exists_pos {d rows cols : ℕ} {P : Halfspaces d rows}
    {V : Fin cols → Fin d → ℝ} (hP : IsFullPresentation P V) (i : Fin rows) :
    ∃ c, 0 < slackMatrix P V i c := by
  obtain ⟨u, hu⟩ := hP.1
  obtain ⟨v, hv, hle⟩ := exists_extreme_le hP.2.1 (P.rowFunctional i) (interior_subset hu)
  have hv' : v ∈ range V := hP.2.2.2.2.symm ▸ hv
  obtain ⟨c, rfl⟩ := hv'
  exact ⟨c, sub_pos.mpr (hle.trans_lt (P.row_lt_of_interior hP.2.2.1 hu i))⟩

/-- The slack matrix is entrywise nonnegative because every enumerated vertex is feasible. -/
theorem slackMatrix_nonneg {d rows cols : ℕ} {P : Halfspaces d rows}
    {V : Fin cols → Fin d → ℝ} (hP : IsFullPresentation P V) (i : Fin rows) (c : Fin cols) :
    0 ≤ slackMatrix P V i c := by
  have hv : V c ∈ P.feasibleSet.extremePoints ℝ := hP.2.2.2.2 ▸ mem_range_self c
  exact sub_nonneg.mpr (row_le_of_feasible (extremePoints_subset hv) i)

/-- A full presentation has a vertex on each of its facets. -/
theorem slackMatrix_exists_zero {d rows cols : ℕ} {P : Halfspaces d rows}
    {V : Fin cols → Fin d → ℝ} (hP : IsFullPresentation P V) (i : Fin rows) :
    ∃ c, slackMatrix P V i c = 0 := by
  obtain ⟨x, hx, hxi, _⟩ := P.facet_strict_point hP.1 hP.2.2.1 i
  let F := (P.rowFunctional i).toExposed P.feasibleSet
  have hF : IsExposed ℝ P.feasibleSet F := fun _ => ⟨P.rowFunctional i, rfl⟩
  have hxF : x ∈ F := ⟨hx, fun y hy => hxi ▸ row_le_of_feasible hy i⟩
  obtain ⟨v, hv⟩ := (hF.isCompact hP.2.1).extremePoints_nonempty ⟨x, hxF⟩
  have hvF : v ∈ F := extremePoints_subset hv
  have hvi : P.rowFunctional i v = P.bound i :=
    (row_le_of_feasible hvF.1 i).antisymm (hxi ▸ hvF.2 x hx)
  have hv' : v ∈ range V := hP.2.2.2.2.symm ▸ hF.isExtreme.extremePoints_subset_extremePoints hv
  obtain ⟨c, rfl⟩ := hv'
  exact ⟨c, sub_eq_zero.mpr hvi.symm⟩

/-- For distinct rows, the first facet has a vertex strictly off the second facet.
These are the zero/positive witnesses required by the nonnegative-rank wedge lemma. -/
theorem slackMatrix_exists_zero_pos {d rows cols : ℕ} {P : Halfspaces d rows}
    {V : Fin cols → Fin d → ℝ} (hP : IsFullPresentation P V) {i j : Fin rows} (hij : i ≠ j) :
    ∃ c, slackMatrix P V i c = 0 ∧ 0 < slackMatrix P V j c := by
  obtain ⟨x, hx, hxi, hxs⟩ := P.facet_strict_point hP.1 hP.2.2.1 i
  let F := (P.rowFunctional i).toExposed P.feasibleSet
  have hF : IsExposed ℝ P.feasibleSet F := fun _ => ⟨P.rowFunctional i, rfl⟩
  have hxF : x ∈ F := ⟨hx, fun y hy => hxi ▸ row_le_of_feasible hy i⟩
  obtain ⟨v, hv, hle⟩ := exists_extreme_le (hF.isCompact hP.2.1) (P.rowFunctional j) hxF
  have hvF : v ∈ F := extremePoints_subset hv
  have hvi : P.rowFunctional i v = P.bound i :=
    (row_le_of_feasible hvF.1 i).antisymm (hxi ▸ hvF.2 x hx)
  have hv' : v ∈ range V := hP.2.2.2.2.symm ▸ hF.isExtreme.extremePoints_subset_extremePoints hv
  obtain ⟨c, rfl⟩ := hv'
  exact ⟨c, sub_eq_zero.mpr hvi.symm, sub_pos.mpr (hle.trans_lt (hxs j hij.symm))⟩

end

end NLA.NR02

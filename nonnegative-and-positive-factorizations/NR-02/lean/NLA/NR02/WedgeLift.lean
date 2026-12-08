import NLA.NR02.WedgeGeometry

/-! Simultaneous wedge lifts in real product coordinates. -/

namespace NLA.NR02

open Set

noncomputable section

/-- Over every omitted facet, retain the interval between its two slack endpoints. -/
def wedgeSet {d rows : ℕ} (P : Halfspaces d rows) (O : Finset (Fin rows)) :
    Set ((Fin d → ℝ) × (O → ℝ)) :=
  {w | w.1 ∈ P.feasibleSet ∧ ∀ i : O, 0 ≤ w.2 i ∧ w.2 i ≤ P.slack i.1 w.1}

private theorem slack_combination {d rows : ℕ} (P : Halfspaces d rows) (i : Fin rows)
    (a b : ℝ) (hab : a + b = 1) (x y : Fin d → ℝ) :
    P.slack i (a • x + b • y) = a * P.slack i x + b * P.slack i y := by
  simp only [Halfspaces.slack, map_add, map_smul, smul_eq_mul]
  nlinarith only [congrArg (fun u : ℝ => u * P.bound i) hab]

private theorem endpoint_of_wedge_extreme {d rows : ℕ} {P : Halfspaces d rows}
    {O : Finset (Fin rows)} {w : (Fin d → ℝ) × (O → ℝ)}
    (hw : w ∈ (wedgeSet P O).extremePoints ℝ) (i : O) :
    w.2 i = 0 ∨ w.2 i = P.slack i.1 w.1 := by
  classical
  by_contra! hn
  have hlo : 0 < w.2 i := lt_of_le_of_ne (hw.1.2 i).1 hn.1.symm
  have hhi : w.2 i < P.slack i.1 w.1 := lt_of_le_of_ne (hw.1.2 i).2 hn.2
  let c := min (w.2 i) (P.slack i.1 w.1 - w.2 i) / 2
  have hc : 0 < c := div_pos (lt_min hlo (sub_pos.mpr hhi)) (by norm_num)
  have hcl : c ≤ w.2 i := by
    have h := min_le_left (w.2 i) (P.slack i.1 w.1 - w.2 i)
    dsimp [c]
    linarith
  have hcu : c ≤ P.slack i.1 w.1 - w.2 i := by
    have h := min_le_right (w.2 i) (P.slack i.1 w.1 - w.2 i)
    dsimp [c]
    linarith
  let z : (Fin d → ℝ) × (O → ℝ) := (0, Pi.single i c)
  have hp : w - z ∈ wedgeSet P O := by
    refine ⟨by simpa [z] using hw.1.1, fun j => ?_⟩
    by_cases hji : j = i
    · subst j
      change 0 ≤ w.2 i - z.2 i ∧
        w.2 i - z.2 i ≤ P.slack i.1 (w.1 - 0)
      simp only [z, Pi.single_eq_same, sub_zero]
      constructor <;> linarith
    · simpa [z, Pi.single_eq_of_ne hji] using hw.1.2 j
  have hq : w + z ∈ wedgeSet P O := by
    refine ⟨by simpa [z] using hw.1.1, fun j => ?_⟩
    by_cases hji : j = i
    · subst j
      change 0 ≤ w.2 i + z.2 i ∧
        w.2 i + z.2 i ≤ P.slack i.1 (w.1 + 0)
      simp only [z, Pi.single_eq_same, add_zero]
      constructor <;> linarith
    · simpa [z, Pi.single_eq_of_ne hji] using hw.1.2 j
  have he := hw.2 hp hq (mem_openSegment_sub_add (𝕜 := ℝ) (x := w) (y := z))
  have hh : w.2 i - c = w.2 i := by
    simpa [z] using congrArg (fun v : (Fin d → ℝ) × (O → ℝ) => v.2 i) he
  linarith

/-- Wedge vertices are exactly the base vertices with each added coordinate
at an endpoint. An interval of length zero has just one possible lift value. -/
theorem mem_wedge_extremePoints {d rows : ℕ} {P : Halfspaces d rows}
    {O : Finset (Fin rows)} {w : (Fin d → ℝ) × (O → ℝ)} :
    w ∈ (wedgeSet P O).extremePoints ℝ ↔
      w.1 ∈ P.feasibleSet.extremePoints ℝ ∧
      ∀ i : O, w.2 i = 0 ∨ w.2 i = P.slack i.1 w.1 := by
  classical
  constructor
  · intro hw
    have hend := endpoint_of_wedge_extreme hw
    refine ⟨⟨hw.1.1, ?_⟩, hend⟩
    let lift (x : Fin d → ℝ) : (Fin d → ℝ) × (O → ℝ) :=
      (x, fun i => if w.2 i = 0 then 0 else P.slack i.1 x)
    have hLift (x : Fin d → ℝ) (hx : x ∈ P.feasibleSet) : lift x ∈ wedgeSet P O := by
      refine ⟨hx, fun i => ?_⟩
      have hi := (P.mem_iff_slack_nonneg x).mp hx i.1
      change 0 ≤ (if w.2 i = 0 then 0 else P.slack i.1 x) ∧
        (if w.2 i = 0 then 0 else P.slack i.1 x) ≤ P.slack i.1 x
      split_ifs <;> simp [hi]
    have hwLift : lift w.1 = w := by
      refine Prod.ext rfl (funext fun i => ?_)
      change (if w.2 i = 0 then 0 else P.slack i.1 w.1) = w.2 i
      split_ifs with h
      · exact h.symm
      · exact ((hend i).resolve_left h).symm
    intro x hx y hy hxy
    obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
    have hmix : a • lift x + b • lift y = w := by
      rw [← hwLift, ← he]
      refine Prod.ext rfl (funext fun i => ?_)
      change a * (if w.2 i = 0 then 0 else P.slack i.1 x) +
        b * (if w.2 i = 0 then 0 else P.slack i.1 y) =
        (if w.2 i = 0 then 0 else P.slack i.1 (a • x + b • y))
      split_ifs
      · ring
      · exact (slack_combination P i.1 a b hab x y).symm
    exact congrArg Prod.fst (hw.2 (hLift x hx) (hLift y hy) ⟨a, b, ha, hb, hab, hmix⟩)
  · rintro ⟨hw, hend⟩
    have hfeas : w ∈ wedgeSet P O := by
      refine ⟨hw.1, fun i => ?_⟩
      have hi := (P.mem_iff_slack_nonneg w.1).mp hw.1 i.1
      rcases hend i with h | h <;> simp [h, hi]
    refine ⟨hfeas, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
    have hbase : w.1 ∈ openSegment ℝ x.1 y.1 :=
      ⟨a, b, ha, hb, hab, congrArg Prod.fst he⟩
    obtain ⟨hxe, hye⟩ := (mem_extremePoints.mp hw).2 x.1 hx.1 y.1 hy.1 hbase
    refine Prod.ext hxe (funext fun i => ?_)
    have hcoef : a * x.2 i + b * y.2 i = w.2 i :=
      congrArg (fun z : (Fin d → ℝ) × (O → ℝ) => z.2 i) he
    have hxhi : x.2 i ≤ P.slack i.1 w.1 := hxe ▸ (hx.2 i).2
    have hyhi : y.2 i ≤ P.slack i.1 w.1 := hye ▸ (hy.2 i).2
    rcases hend i with hi | hi
    · rw [hi]
      apply le_antisymm _ (hx.2 i).1
      by_contra! hpos
      have hp := mul_pos ha hpos
      have hq := mul_nonneg hb.le (hy.2 i).1
      linarith only [hcoef, hi, hp, hq]
    · rw [hi]
      apply le_antisymm hxhi
      by_contra! hlt
      have hp := mul_lt_mul_of_pos_left hlt ha
      have hq := mul_le_mul_of_nonneg_left hyhi hb.le
      have hsum : a * P.slack i.1 w.1 + b * P.slack i.1 w.1 = P.slack i.1 w.1 := by
        rw [← add_mul, hab, one_mul]
      linarith only [hp, hq, hsum, hcoef, hi]

/-- A finite wedge over a compact base is compact. The added coordinate is
represented by its fraction of the available slack, even when that slack is zero. -/
theorem isCompact_wedgeSet {d rows : ℕ} {P : Halfspaces d rows}
    (hP : IsCompact P.feasibleSet) (O : Finset (Fin rows)) :
    IsCompact (wedgeSet P O) := by
  let U : Set (O → ℝ) := {z | ∀ i, z i ∈ Icc 0 1}
  let f (w : (Fin d → ℝ) × (O → ℝ)) : (Fin d → ℝ) × (O → ℝ) :=
    (w.1, fun i => w.2 i * P.slack i.1 w.1)
  have hcont : Continuous f := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro i
    have hleft : Continuous (fun w : (Fin d → ℝ) × (O → ℝ) => w.2 i) :=
      (continuous_apply i).comp continuous_snd
    have hright : Continuous (fun w : (Fin d → ℝ) × (O → ℝ) => P.slack i.1 w.1) :=
      continuous_const.sub ((P.rowFunctional i.1).continuous.comp continuous_fst)
    exact hleft.mul hright
  have hU : IsCompact U := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hImage : f '' (P.feasibleSet ×ˢ U) = wedgeSet P O := by
    ext w
    constructor
    · rintro ⟨x, ⟨hx, hu⟩, rfl⟩
      refine ⟨hx, fun i => ?_⟩
      have hs := (P.mem_iff_slack_nonneg x.1).mp hx i.1
      refine ⟨mul_nonneg (hu i).1 hs, ?_⟩
      have h := mul_le_mul_of_nonneg_right (hu i).2 hs
      simpa [f] using h
    · intro hw
      let α (i : O) := if P.slack i.1 w.1 = 0 then 0 else w.2 i / P.slack i.1 w.1
      refine ⟨(w.1, α), ⟨hw.1, ?_⟩, Prod.ext rfl (funext fun i => ?_)⟩
      · intro i
        have hσ := (P.mem_iff_slack_nonneg w.1).mp hw.1 i.1
        dsimp [α]
        split_ifs with hi
        · exact ⟨le_rfl, zero_le_one⟩
        · have hs := lt_of_le_of_ne hσ (Ne.symm hi)
          exact ⟨div_nonneg (hw.2 i).1 hσ, (div_le_one hs).mpr (hw.2 i).2⟩
      · change α i * P.slack i.1 w.1 = w.2 i
        dsimp [α]
        split_ifs with hi
        · have hzi := (hw.2 i).2
          rw [hi] at hzi
          simp [hi, ((hw.2 i).1.antisymm hzi).symm]
        · exact div_mul_cancel₀ _ hi
  rw [← hImage]
  exact (hP.prod hU).image hcont

/-- Strict feasibility of the base and midpoint choices give a full-dimensional wedge. -/
theorem interior_wedgeSet_nonempty {d rows : ℕ} {P : Halfspaces d rows}
    (hP : (interior P.feasibleSet).Nonempty) (hirr : P.IsIrredundant)
    (O : Finset (Fin rows)) : (interior (wedgeSet P O)).Nonempty := by
  let U : Set ((Fin d → ℝ) × (O → ℝ)) :=
    (Prod.fst ⁻¹' interior P.feasibleSet) ∩
      ⋂ i : O, {w | 0 < w.2 i ∧ w.2 i < P.slack i.1 w.1}
  have hOpen : IsOpen U := by
    refine (isOpen_interior.preimage continuous_fst).inter (isOpen_iInter_of_finite fun i => ?_)
    have hleft : Continuous (fun w : (Fin d → ℝ) × (O → ℝ) => w.2 i) :=
      (continuous_apply i).comp continuous_snd
    have hright : Continuous (fun w : (Fin d → ℝ) × (O → ℝ) => P.slack i.1 w.1) :=
      continuous_const.sub ((P.rowFunctional i.1).continuous.comp continuous_fst)
    exact (isOpen_lt continuous_const hleft).inter (isOpen_lt hleft hright)
  have hsub : U ⊆ wedgeSet P O := by
    intro w hw
    refine ⟨interior_subset hw.1, fun i => ?_⟩
    have hi := mem_iInter.mp hw.2 i
    exact ⟨hi.1.le, hi.2.le⟩
  obtain ⟨x, hx⟩ := hP
  let w : (Fin d → ℝ) × (O → ℝ) := (x, fun i => P.slack i.1 x / 2)
  have hw : w ∈ U := by
    refine ⟨hx, mem_iInter.mpr fun i => ?_⟩
    have hpos : 0 < P.slack i.1 x := sub_pos.mpr (P.row_lt_of_interior hirr hx i.1)
    change 0 < P.slack i.1 x / 2 ∧ P.slack i.1 x / 2 < P.slack i.1 x
    constructor <;> linarith
  exact ⟨w, (interior_maximal hsub hOpen) hw⟩

end

end NLA.NR02

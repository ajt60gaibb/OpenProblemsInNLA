import NLA.NR02.BaseVertices

namespace NLA.NR02.LiuBase

open scoped BigOperators
open LiuGraph Set
noncomputable section

abbrev Free := {v : Vertex // v ≠ gaugeNode}

def freeEquiv : Free ≃ Fin 11 := Fintype.equivOfCardEq (by decide)
def rowEquiv : Option Pair ≃ Fin 37 := Fintype.equivOfCardEq (by decide)
def colEquiv : Column ≃ Fin 39 := Fintype.equivOfCardEq (by decide)

def drop (y : Vertex → ℝ) (j : Fin 11) : ℝ := y (freeEquiv.symm j).val

def lift (x : Fin 11 → ℝ) (v : Vertex) : ℝ :=
  if hv : v ≠ gaugeNode then x (freeEquiv ⟨v, hv⟩) else 0

theorem lift_gauge_zero (x : Fin 11 → ℝ) : lift x gaugeNode = 0 := by simp [lift]

theorem drop_lift (x : Fin 11 → ℝ) : drop (lift x) = x := by
  ext j
  simp [drop, lift, (freeEquiv.symm j).property]

theorem lift_drop_of_gauge {y : Vertex → ℝ} (hy : y gaugeNode = 0) : lift (drop y) = y := by
  funext v
  by_cases hv : v = gaugeNode
  · subst v
    simp [lift, hy]
  · simp [lift, drop, hv]

theorem lift_lin (a b : ℝ) (x y : Fin 11 → ℝ) :
    lift (a • x + b • y) = a • lift x + b • lift y := by
  funext v
  simp only [Pi.add_apply, Pi.smul_apply, lift]
  by_cases hv : v ≠ gaugeNode <;> simp [hv]

theorem continuous_drop : Continuous drop := continuous_pi fun _ => continuous_apply _

theorem sum_lift (x : Fin 11 → ℝ) : ∑ v, lift x v = ∑ i, x i := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ gaugeNode, lift_gauge_zero, zero_add]
  exact Fintype.sum_equiv freeEquiv _ _ (fun v => by simp [lift, v.property])

def weight (v : Vertex) (i : Fin 11) : ℝ := if (freeEquiv.symm i).val = v then 1 else 0

theorem sum_weight (x : Fin 11 → ℝ) (v : Vertex) : ∑ i, weight v i * x i = lift x v := by
  by_cases hv : v ≠ gaugeNode
  · have he (i : Fin 11) : ((freeEquiv.symm i).val = v) ↔ i = freeEquiv ⟨v, hv⟩ := by
      rw [← freeEquiv.symm_apply_eq]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [weight, lift, hv, he, ite_mul]
  · have hv' : v = gaugeNode := not_ne_iff.mp hv
    subst v
    have hf (i : Fin 11) : (freeEquiv.symm i).val ≠ gaugeNode := (freeEquiv.symm i).property
    simp [weight, lift, hf]

def base (L : ℝ) : Halfspaces 11 37 where
  normal i j := (rowEquiv.symm i).elim 1 (fun q => -(weight (evenNode q.1) j + weight (oddNode q.2) j))
  bound i := (rowEquiv.symm i).elim L (fun q => gamma q.1.1 q.2.1)

def fullSlack (L : ℝ) (o : Option Pair) (y : Vertex → ℝ) : ℝ :=
  o.elim (L - ∑ v, y v) (fun q => rowPair q y)

theorem base_slack (L : ℝ) (o : Option Pair) (x : Fin 11 → ℝ) :
    (base L).bound (rowEquiv o) - (∑ j, (base L).normal (rowEquiv o) j * x j) =
      fullSlack L o (lift x) := by
  cases o with
  | none => simp [base, fullSlack, sum_lift]
  | some q =>
    simp [base, fullSlack, rowPair, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      sum_weight]
    ring

theorem mem_base_iff (L : ℝ) (x : Fin 11 → ℝ) :
    x ∈ (base L).feasibleSet ↔ lift x ∈ FullSet L := by
  change (∀ i, ∑ j, (base L).normal i j * x j ≤ (base L).bound i) ↔
    lift x gaugeNode = 0 ∧ PairFeasible (lift x) ∧ ∑ v, lift x v ≤ L
  constructor
  · intro h
    refine ⟨lift_gauge_zero x, ?_, ?_⟩
    · intro q
      have hs := sub_nonneg.mpr (h (rowEquiv (some q)))
      rw [base_slack] at hs
      exact hs
    · apply sub_nonneg.mp
      change 0 ≤ fullSlack L none (lift x)
      rw [← base_slack L none x]
      exact sub_nonneg.mpr (h (rowEquiv none))
  · rintro ⟨_, hp, hs⟩ i
    obtain ⟨o, rfl⟩ := rowEquiv.surjective i
    apply sub_nonneg.mp
    rw [base_slack]
    cases o with
    | none => exact sub_nonneg.mpr hs
    | some q => exact hp q

theorem base_compact {L : ℝ} (hL : 0 < L) : IsCompact (base L).feasibleSet := by
  have he : (base L).feasibleSet = drop '' FullSet L := by
    ext x
    constructor
    · intro hx
      exact ⟨lift x, (mem_base_iff L x).mp hx, drop_lift x⟩
    · rintro ⟨y, hy, rfl⟩
      exact (mem_base_iff L _).mpr (by rwa [lift_drop_of_gauge hy.1])
  rw [he]
  exact (fullSet_compact hL).image continuous_drop

def vertices (L : ℝ) (i : Fin 39) : Fin 11 → ℝ := drop (fullPoint L (colEquiv.symm i))

theorem lift_vertices (L : ℝ) (i : Fin 39) : lift (vertices L i) = fullPoint L (colEquiv.symm i) :=
  lift_drop_of_gauge (gauge_at _)

theorem vertices_inj {L : ℝ} (hL : 1 < L) : Function.Injective (vertices L) := by
  intro i j h
  have he := congrArg lift h
  simp only [lift_vertices] at he
  exact colEquiv.symm.injective (fullPoint_inj hL he)

theorem lift_mem_extreme_iff (L : ℝ) (x : Fin 11 → ℝ) :
    x ∈ (base L).feasibleSet.extremePoints ℝ ↔ lift x ∈ (FullSet L).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left, mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hx, he⟩
    refine ⟨(mem_base_iff L x).mp hx, ?_⟩
    rintro y hy z hz ⟨a, b, ha, hb, hab, habyz⟩
    have hy' : drop y ∈ (base L).feasibleSet := (mem_base_iff L _).mpr (by rwa [lift_drop_of_gauge hy.1])
    have hz' : drop z ∈ (base L).feasibleSet := (mem_base_iff L _).mpr (by rwa [lift_drop_of_gauge hz.1])
    have hseg : x ∈ openSegment ℝ (drop y) (drop z) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have h := congrArg drop habyz
      change a • drop y + b • drop z = drop (lift x) at h
      rwa [drop_lift] at h
    have hh := congrArg lift (he (drop y) hy' (drop z) hz' hseg)
    simpa only [lift_drop_of_gauge hy.1] using hh
  · rintro ⟨hx, he⟩
    refine ⟨(mem_base_iff L x).mpr hx, ?_⟩
    rintro y hy z hz ⟨a, b, ha, hb, hab, habyz⟩
    have hseg : lift x ∈ openSegment ℝ (lift y) (lift z) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hh := congrArg lift habyz
      rwa [lift_lin] at hh
    have hh := congrArg drop (he (lift y) ((mem_base_iff L y).mp hy)
      (lift z) ((mem_base_iff L z).mp hz) hseg)
    simpa only [drop_lift] using hh

theorem vertices_range {L : ℝ} (hL : 0 < L) :
    Set.range (vertices L) = (base L).feasibleSet.extremePoints ℝ := by
  ext x
  rw [lift_mem_extreme_iff, fullSet_extremePoints hL]
  constructor
  · rintro ⟨i, rfl⟩
    rw [lift_vertices]
    exact Set.mem_range_self _
  · rintro ⟨c, hc⟩
    exact ⟨colEquiv c, by rw [vertices, Equiv.symm_apply_apply, hc, drop_lift]⟩

def edgeRows : Edge ↪ Fin 37 :=
  ⟨fun e => rowEquiv (some (pairIndex e)), fun _ _ h => pairIndex_inj (Option.some.inj (rowEquiv.injective h))⟩

theorem base_graph_slack (L : ℝ) (e : Edge) (c : Column) :
    slackMatrix (base L) (vertices L) (edgeRows e) (colEquiv c) = LiuGraph.matrix L e c := by
  change _ - _ = _
  rw [show edgeRows e = rowEquiv (some (pairIndex e)) from rfl, base_slack, lift_vertices,
    Equiv.symm_apply_apply]
  exact rowPair_fullPoint L e c

end
end NLA.NR02.LiuBase

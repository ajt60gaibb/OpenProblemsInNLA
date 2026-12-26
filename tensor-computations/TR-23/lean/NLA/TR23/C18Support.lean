import TR23.ExchangeFinite
import NLA.TR28.BalancedType
import NLA.TR28.Hash

/-! The literal paired C18 support as a three-partite coordinate hypergraph. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section

namespace NLA.TR23.C18

open scoped BigOperators
open Finset _root_.TR23.Exchange

abbrev Letter := ↥tightSupport
abbrev Coord := TightCoord
abbrev Columns (N : ℕ) := Fin N → Letter
abbrev Edge (N : ℕ) := Fin 3 → Fin N → Coord

theorem letter_card : Fintype.card Letter = 54 := by
  rw [Fintype.card_coe, finite_tight_support_card]

/-- Read one local word in each original mode, without grouping different modes. -/
def wordEdge {N : ℕ} (I : Columns N) : Edge N :=
  fun i t => tripleCoord (I t).val i

theorem tripleCoord_injective : Function.Injective (fun p : Triple Coord => tripleCoord p) := by
  intro p q h
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) (congrFun h 2)

theorem wordEdge_injective {N : ℕ} : Function.Injective (wordEdge (N := N)) := by
  intro I J h
  funext t
  apply Subtype.ext
  apply tripleCoord_injective
  funext i
  exact congrFun (congrFun h i) t

private theorem coefficient_zero_or_one (a b c : Coord) :
    tightCoefficient a b c = 0 ∨ tightCoefficient a b c = 1 := by
  cases a <;> cases b <;> cases c <;> simp only [tightCoefficient, true_or]
  all_goals split <;> simp

/-- The actual coefficient of the tensor power in these three grouped mode words. -/
def coefficient {N : ℕ} (x : Edge N) : ℤ :=
  ∏ t, tightCoefficient (x 0 t) (x 1 t) (x 2 t)

theorem power_coefficient_zero_or_one {N : ℕ} (x : Edge N) :
    coefficient x = 0 ∨ coefficient x = 1 := by
  classical
  by_cases h : ∀ t, tightCoefficient (x 0 t) (x 1 t) (x 2 t) = 1
  · exact Or.inr (prod_eq_one fun t _ => h t)
  · obtain ⟨t, ht⟩ := not_forall.mp h
    exact Or.inl (prod_eq_zero (mem_univ t) ((coefficient_zero_or_one _ _ _).resolve_right ht))

/-- All edges in the original coefficient-one support. -/
def fullSupport (N : ℕ) : Finset (Edge N) := by
  classical
  exact univ.image wordEdge

theorem mem_fullSupport {N : ℕ} {x : Edge N} : x ∈ fullSupport N ↔ coefficient x = 1 := by
  classical
  constructor
  · intro hx
    obtain ⟨I, _, rfl⟩ := mem_image.mp hx
    apply prod_eq_one
    intro t _
    exact (mem_filter.mp (I t).property).2
  · intro h
    have hl (t : Fin N) : ((x 0 t, x 1 t), x 2 t) ∈ tightSupport := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (coefficient_zero_or_one _ _ _).resolve_left
        (fun hz => zero_ne_one ((prod_eq_zero (mem_univ t) hz).symm.trans h))
    let I : Columns N := fun t => ⟨((x 0 t, x 1 t), x 2 t), hl t⟩
    refine mem_image.mpr ⟨I, mem_univ _, ?_⟩
    funext i t
    fin_cases i <;> rfl

/-- Only potential first members of collisions are required to be balanced. -/
def candidateEdges (t : ℕ) : Finset (Edge (Fintype.card Letter * t)) := by
  classical
  exact (TR28.balancedSet Letter t).image wordEdge

theorem candidateEdges_subset (t : ℕ) : candidateEdges t ⊆ fullSupport (Fintype.card Letter * t) := by
  classical
  exact Finset.image_subset_image (Finset.subset_univ _)

def SharesMode {N : ℕ} (I J : Columns N) : Prop :=
  ∃ i, wordEdge I i = wordEdge J i

def potentialPairs (t : ℕ) :
    Finset (Columns (Fintype.card Letter * t) × Columns (Fintype.card Letter * t)) := by
  classical
  exact ((TR28.balancedSet Letter t).product univ).filter
    (fun p => p.1 ≠ p.2 ∧ SharesMode p.1 p.2)

theorem mem_potentialPairs {t : ℕ}
    {p : Columns (Fintype.card Letter * t) × Columns (Fintype.card Letter * t)} :
    p ∈ potentialPairs t ↔
      p.1 ∈ TR28.balancedSet Letter t ∧ p.1 ≠ p.2 ∧ SharesMode p.1 p.2 := by
  classical
  simp [potentialPairs]

/-- Interpret the pinned injective tight labels over the hashing field. -/
def fieldEdge {K : Type} [Field K] {N : ℕ} (I : Columns N) : Matrix (Fin 3) (Fin N) K :=
  fun i t => (tightWeight (wordEdge I i t) : K)

theorem fieldEdge_tight {K : Type} [Field K] {N : ℕ} (I : Columns N) :
    TR28.Tight (L := 2) (fieldEdge (K := K) I) := by
  intro t
  have hz := finite_tight_weight_sum (I t).val (I t).property
  rw [Fin.sum_univ_three]
  change (tightWeight (I t).val.1.1 : K) + (tightWeight (I t).val.1.2 : K) +
    (tightWeight (I t).val.2 : K) = 0
  simpa only [Int.cast_add, Int.cast_zero] using congrArg (Int.cast : ℤ → K) hz

theorem sharesMode_field {K : Type} [Field K] {N : ℕ} {I J : Columns N}
    (h : SharesMode I J) : ∃ i, fieldEdge (K := K) I i = fieldEdge J i := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by unfold fieldEdge; rw [hi]⟩

private theorem weight_bounds : ∀ l : Coord, -9 ≤ tightWeight l ∧ tightWeight l ≤ 9 := by
  decide

private theorem cast_weight_injective {p : ℕ} (hp : 18 < p) :
    Function.Injective (fun l : Coord => (tightWeight l : ZMod p)) := by
  intro a b h
  by_contra! hn
  change (tightWeight a : ZMod p) = (tightWeight b : ZMod p) at h
  have hz : (tightWeight a - tightWeight b : ZMod p) = 0 := sub_eq_zero.mpr h
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (tightWeight a - tightWeight b) p).mp
    (by exact_mod_cast hz)
  have hdif : tightWeight a - tightWeight b ≠ 0 :=
    sub_ne_zero.mpr (fun eq => hn (finite_tight_injective eq))
  have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hdif
  have habs : (tightWeight a - tightWeight b).natAbs ≤ (18 : ℤ).natAbs := by
    rw [Int.natAbs_le_iff_sq_le]
    have hl : -18 ≤ tightWeight a - tightWeight b := by
      linarith [(weight_bounds a).1, (weight_bounds b).2]
    have hu : tightWeight a - tightWeight b ≤ 18 := by
      linarith [(weight_bounds a).2, (weight_bounds b).1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 18 + (tightWeight a - tightWeight b) by linarith)]
  simp only [Int.natAbs_natCast] at hle
  norm_num at habs
  omega

/-- Distinct words give at least one independent hash collision equation.
The last mode is determined from the first two by tightness. -/
theorem difference_rank_pos {N p : ℕ} [Fact p.Prime] {I J : Columns N}
    (hp : 18 < p) (hIJ : I ≠ J) :
    1 ≤ Module.finrank (ZMod p)
      (LinearMap.range (TR28.differenceMap (fieldEdge (K := ZMod p) I) (fieldEdge J))) := by
  classical
  let A := fieldEdge (K := ZMod p) I
  let B := fieldEdge (K := ZMod p) J
  let D := TR28.differenceMap A B
  apply Nat.one_le_iff_ne_zero.mpr
  intro hr
  have hbot : D.range = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hpre (i : Fin 2) (t : Fin N) : A i.castSucc t = B i.castSucc t := by
    let v : Fin N → ZMod p := Pi.single t 1
    have hzero : D v = 0 := by
      have hh : D v ∈ D.range := LinearMap.mem_range_self _ _
      rwa [hbot, Submodule.mem_bot] at hh
    have he := congrFun hzero i
    change (∑ s, (B i.castSucc s - A i.castSucc s) * v s) = 0 at he
    have hsub : B i.castSucc t - A i.castSucc t = 0 := by
      simpa [v, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using he
    exact (sub_eq_zero.mp hsub).symm
  have hlast (t : Fin N) : A (Fin.last 2) t = B (Fin.last 2) t := by
    have hsumA := fieldEdge_tight (K := ZMod p) I t
    have hsumB := fieldEdge_tight (K := ZMod p) J t
    change (∑ i, A i t) = 0 at hsumA
    change (∑ i, B i t) = 0 at hsumB
    rw [Fin.sum_univ_castSucc] at hsumA hsumB
    have hsum : (∑ i : Fin 2, A i.castSucc t) = ∑ i : Fin 2, B i.castSucc t :=
      sum_congr rfl (fun i _ => hpre i t)
    exact (eq_neg_of_add_eq_zero_right hsumA).trans
      (((eq_neg_of_add_eq_zero_right hsumB).trans (congrArg Neg.neg hsum.symm))).symm
  apply hIJ
  apply wordEdge_injective
  funext i t
  apply cast_weight_injective hp
  refine Fin.lastCases (hlast t) (fun j => hpre j t) i

end NLA.TR23.C18

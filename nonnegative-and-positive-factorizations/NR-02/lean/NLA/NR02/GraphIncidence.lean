import NLA.NR02.GraphUpper
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset

namespace NLA.NR02.LiuGraph

open scoped BigOperators

def incidentEdges (v : Vertex) : Finset Edge := Finset.univ.filter fun e ↦ starBit v e = 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem incidentEdges_card : ∀ v : Vertex, (incidentEdges v).card = 4 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem incidentEdges_inter_card : ∀ v w : Vertex, v ≠ w →
    (incidentEdges v ∩ incidentEdges w).card ≤ 1 := by decide

theorem incidentEdges_mem {v : Vertex} {e : Edge} :
    e ∈ incidentEdges v ↔ v = (e.1, e.2.1) ∨ v = (e.1 + 1, e.2.2) := by
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold starBit
  split <;> simp_all

variable {B : Type*} [DecidableEq B]

def blockIncident (v : B × Vertex) : Finset (B × Edge) := {v.1} ×ˢ incidentEdges v.2

omit [DecidableEq B] in
theorem blockIncident_card (v : B × Vertex) : (blockIncident v).card = 4 := by
  simp [blockIncident, incidentEdges_card]

theorem blockIncident_inter_card {v w : B × Vertex} (hne : v ≠ w) :
    (blockIncident v ∩ blockIncident w).card ≤ 1 := by
  rcases v with ⟨b, v⟩
  rcases w with ⟨b', w⟩
  by_cases hbb : b = b'
  · subst b'
    have hvw : v ≠ w := fun h ↦ hne (by rw [h])
    have eq : blockIncident (b, v) ∩ blockIncident (b, w) =
        {b} ×ˢ (incidentEdges v ∩ incidentEdges w) := by
      ext e
      simp only [blockIncident, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton]
      tauto
    simpa [eq] using incidentEdges_inter_card v w hvw
  · have hd : Disjoint (blockIncident (b, v)) (blockIncident (b', w)) := by
      refine Finset.disjoint_left.mpr fun e he hf ↦ hbb ?_
      exact ((Finset.mem_singleton.mp (Finset.mem_product.mp he).1).symm.trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp hf).1))
    simp [Finset.disjoint_iff_inter_eq_empty.mp hd]

omit [DecidableEq B] in
theorem blockIncident_endpoint {v : B × Vertex} {e : B × Edge} :
    e ∈ blockIncident v ↔ v = (e.1, e.2.1, e.2.2.1) ∨ v = (e.1, e.2.1 + 1, e.2.2.2) := by
  rcases v with ⟨b, v⟩
  simp only [blockIncident, Finset.mem_product, Finset.mem_singleton, incidentEdges_mem,
    Prod.mk.injEq]
  rw [eq_comm (a := e.1) (b := b)]
  tauto

/-- At least two distinct incident edges per vertex, when counted over any subset of vertices. -/
theorem twice_card_le_incidence_union (V : Finset (B × Vertex)) :
    2 * V.card ≤ (V.biUnion blockIncident).card := by
  classical
  let E := V.biUnion blockIncident
  let R := V.sigma blockIncident
  have hR : R.card = 4 * V.card := by
    simp [R, Finset.card_sigma, blockIncident_card, Nat.mul_comm]
  have hmaps : ∀ a ∈ R, Sigma.snd a ∈ E := by
    intro a ha
    obtain ⟨hv, he⟩ := Finset.mem_sigma.mp ha
    exact Finset.mem_biUnion.mpr ⟨a.1, hv, he⟩
  have hfiber (e : B × Edge) : (R.filter fun a ↦ Sigma.snd a = e).card ≤ 2 := by
    let endpoints : Finset (B × Vertex) := {(e.1, e.2.1, e.2.2.1), (e.1, e.2.1 + 1, e.2.2.2)}
    have hends : endpoints.card ≤ 2 := by simp [endpoints]
    suffices (R.filter fun a ↦ Sigma.snd a = e).card ≤ endpoints.card from this.trans hends
    apply Finset.card_le_card_of_injOn Sigma.fst
    · intro a ha
      have hei : a.2 ∈ blockIncident a.1 := (Finset.mem_sigma.mp (Finset.mem_filter.mp ha).1).2
      have he : a.2 = e := (Finset.mem_filter.mp ha).2
      simpa [endpoints] using blockIncident_endpoint.mp (he ▸ hei)
    · intro a ha b hb heq
      have hae : a.2 = e := (Finset.mem_filter.mp ha).2
      have hbe : b.2 = e := (Finset.mem_filter.mp hb).2
      exact Sigma.ext heq (heq_of_eq (hae.trans hbe.symm))
  have hc : R.card ≤ E.card * 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    simpa using Finset.sum_le_sum (s := E) (fun e _ ↦ hfiber e)
  change 2 * V.card ≤ E.card
  omega

/-- Any nonempty collection without private generators needs more than two
extra generators after the remaining vertices each reserve their own. -/
theorem card_add_two_lt_incidence_union {V : Finset (B × Vertex)} (hV : V.Nonempty) :
    V.card + 2 < (V.biUnion blockIncident).card := by
  classical
  by_cases hlarge : 3 ≤ V.card
  · have h := twice_card_le_incidence_union V
    omega
  by_cases hone : V.card = 1
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
    simp [hv, blockIncident_card]
  · have htwo : V.card = 2 := by have := hV.card_pos; omega
    obtain ⟨v, w, hvw, hVeq⟩ := Finset.card_eq_two.mp htwo
    have hinter := blockIncident_inter_card hvw
    have hsum := Finset.card_union_add_card_inter (blockIncident v) (blockIncident w)
    rw [blockIncident_card, blockIncident_card] at hsum
    rw [htwo, hVeq, Finset.biUnion_insert, Finset.singleton_biUnion]
    omega

end NLA.NR02.LiuGraph

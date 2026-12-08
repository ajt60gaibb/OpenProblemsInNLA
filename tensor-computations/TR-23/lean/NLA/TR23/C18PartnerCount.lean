import NLA.TR23.C18Support
import TR28.Counting

/-! A shared mode gives an explicit balanced-word collision count for C18. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

noncomputable section

namespace NLA.TR23.C18

open scoped BigOperators
open Finset _root_.TR23.Exchange

/-- The count per group of 54 letters when one local word is fixed. -/
def partnerBase : ℕ := 18^18 * 2^36

private def modeFiber (i : Fin 3) (x : Coord) : Finset Letter := by
  classical
  exact univ.filter (fun l => tripleCoord l.val i = x)

private theorem modeFiber_card (i : Fin 3) (x : Coord) :
    (modeFiber i x).card = if x = Sum.inl () then 18 else 2 := by
  classical
  let e : Letter ↪ Triple Coord := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (modeFiber i x).map e = tightSupport.filter (fun l => tripleCoord l i = x) := by
    ext l
    constructor
    · intro h
      obtain ⟨w, hw, rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨w.property, (mem_filter.mp hw).2⟩
    · intro h
      obtain ⟨hl, hx⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨⟨l, hl⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  rw [← card_map e, he]
  exact finite_tight_marginals i x

private def sameMode (i : Fin 3) (a b : Letter) : Prop :=
  tripleCoord b.val i = tripleCoord a.val i

private theorem modeFiber_product (i : Fin 3) (t : ℕ) :
    (∏ a : Letter, (TR28.relationFiber (sameMode i) a).card ^ t) = partnerBase ^ t := by
  classical
  let Z := modeFiber i (.inl ())
  let U := (univ : Finset Letter).filter fun a => tripleCoord a.val i ≠ Sum.inl ()
  have hZ : Z.card = 18 := by simp [Z, modeFiber_card]
  have hU : U.card = 36 := by
    have hcards := card_filter_add_card_filter_not (s := (univ : Finset Letter))
      (p := fun a => tripleCoord a.val i = Sum.inl ())
    change Z.card + U.card = _ at hcards
    rw [card_univ, letter_card, hZ] at hcards
    omega
  have hFiber (a : Letter) :
      (TR28.relationFiber (sameMode i) a).card =
        if tripleCoord a.val i = Sum.inl () then 18 else 2 := by
    have he : TR28.relationFiber (sameMode i) a = modeFiber i (tripleCoord a.val i) := by
      ext l
      simp [TR28.relationFiber, modeFiber, sameMode]
    rw [he, modeFiber_card]
  simp_rw [hFiber]
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun a : Letter => tripleCoord a.val i = Sum.inl ())]
  change (∏ a ∈ Z, (if tripleCoord a.val i = Sum.inl () then 18 else 2) ^ t) *
    (∏ a ∈ U, (if tripleCoord a.val i = Sum.inl () then 18 else 2) ^ t) = _
  have hZprod : (∏ a ∈ Z, (if tripleCoord a.val i = Sum.inl () then 18 else 2) ^ t) = 18 ^ (18 * t) := by
    calc
      _ = ∏ _a ∈ Z, (18 : ℕ) ^ t := by
        apply prod_congr rfl
        intro a ha
        rw [if_pos (mem_filter.mp ha).2]
      _ = _ := by rw [prod_const, hZ, ← pow_mul, Nat.mul_comm t]
  have hUprod : (∏ a ∈ U, (if tripleCoord a.val i = Sum.inl () then 18 else 2) ^ t) = 2 ^ (36 * t) := by
    calc
      _ = ∏ _a ∈ U, (2 : ℕ) ^ t := by
        apply prod_congr rfl
        intro a ha
        rw [if_neg (mem_filter.mp ha).2]
      _ = _ := by rw [prod_const, hU, ← pow_mul, Nat.mul_comm t]
  rw [hZprod, hUprod, partnerBase, mul_pow, ← pow_mul, ← pow_mul]

/-- All possible partners agreeing in one fixed mode, with no balancing
hypothesis on the partner, have the indicated cardinality. -/
theorem oneModePartners_card {t : ℕ} (I : Columns (Fintype.card Letter * t))
    (hI : I ∈ TR28.balancedSet Letter t) (i : Fin 3) :
    ((univ : Finset (Columns (Fintype.card Letter * t))).filter
      (fun J => wordEdge I i = wordEdge J i)).card = partnerBase ^ t := by
  classical
  have he : (univ.filter (fun J => wordEdge I i = wordEdge J i)) =
      TR28.allPartners (sameMode i) I := by
    ext J
    unfold TR28.allPartners
    constructor
    · intro h
      have hw := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨mem_univ _, fun n => (congrFun hw n).symm⟩
    · intro h
      have hw := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨mem_univ _, funext (fun n => (hw n).symm)⟩
  rw [he, TR28.balanced_partner_count _ _ _ (sameMode i) I (TR28.mem_balancedSet.mp hI)]
  exact modeFiber_product i t

/-- Count every possible distinct ordered collision, taking the union over shared modes. -/
theorem potentialPairs_card_le (t : ℕ) :
    (potentialPairs t).card ≤ ((TR28.balancedSet Letter t).card) * 3 * partnerBase^t := by
  classical
  let A := TR28.balancedSet Letter t
  let S (i : Fin 3) : Finset (Columns (Fintype.card Letter * t) × Columns (Fintype.card Letter * t)) :=
    (A.product univ).filter (fun p => wordEdge p.1 i = wordEdge p.2 i)
  have hsub : potentialPairs t ⊆ (univ : Finset (Fin 3)).biUnion S := by
    intro p hp
    obtain ⟨hI, _, i, hi⟩ := mem_potentialPairs.mp hp
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_product.mpr ⟨hI, mem_univ _⟩, hi⟩⟩
  have hS (i : Fin 3) : (S i).card = A.card * partnerBase^t := by
    unfold S
    rw [card_filter, Finset.product_eq_sprod, sum_product]
    have hinner (I : Columns (Fintype.card Letter * t)) (hI : I ∈ A) :
        (∑ J : Columns (Fintype.card Letter * t), if wordEdge I i = wordEdge J i then 1 else 0) =
          partnerBase ^ t := by
      simpa only [Finset.card_filter] using oneModePartners_card I hI i
    calc
      _ = ∑ _I ∈ A, partnerBase ^ t := sum_congr rfl hinner
      _ = _ := by simp
  calc
    _ ≤ ((univ : Finset (Fin 3)).biUnion S).card := card_le_card hsub
    _ ≤ ∑ i : Fin 3, (S i).card := card_biUnion_le
    _ = _ := by
      simp only [hS, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end NLA.TR23.C18

import NLA.AC12.SuffixBound
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin

open Finset

set_option autoImplicit false

namespace NLA.AC12

/-- Prepend an arbitrary number of all-ones columns to a family of active columns. -/
def withCommonColumns {ι δ κ : Type} (A : ι → κ → ℤ) (i : ι) : δ ⊕ κ → ℤ :=
  Sum.elim (fun _ => 1) (A i)

section

variable {α β δ ε : Type} [Fintype α] [Fintype β] [Fintype δ] [Fintype ε]
variable [DecidableEq α] [DecidableEq β] [DecidableEq δ] [DecidableEq ε]

/-- The selected active columns are supplemented by enough identical ones
columns to reach the suffix size. Unavailable and oversized coordinates are
zero, as in the enumeration's unpacked state. -/
def minorProfile (commonCount : ℕ) (A : β → ε → ℤ) (s : Finset ε) : ℤ :=
  let r := Fintype.card β
  if s.card ≤ r ∧ r - s.card ≤ commonCount then
    matchingPermanent
      (withCommonColumns (δ := Fin (r - s.card)) (fun i (j : ↥s) => A i j.val))
  else 0

def disjSumColumns (c : Finset δ) (s : Finset ε) :
    (↥c ⊕ ↥s) ≃ ↥(c.disjSum s) :=
  ((Equiv.subtypeEquivRight fun _ => (inl_mem_disjSum (s := c) (t := s)).symm).sumCongr
    (Equiv.subtypeEquivRight fun _ => (inr_mem_disjSum (s := c) (t := s)).symm)).trans
      (Equiv.subtypeSum (p := fun j => j ∈ c.disjSum s)).symm

omit [Fintype ε] in
/-- For any selected columns of a compatible size, the suffix permanent is
exactly its profile coordinate. The particular common columns do not matter. -/
theorem matchingPermanent_disjSum_eq_profile (A : β → (δ ⊕ ε) → ℤ)
    (ones : ∀ i j, A i (Sum.inl j) = 1) (c : Finset δ) (s : Finset ε)
    (size : c.card + s.card = Fintype.card β) :
    matchingPermanent (fun i (j : ↥(c.disjSum s)) => A i j.val) =
      minorProfile (Fintype.card δ) (fun i j => A i (Sum.inr j)) s := by
  have commonSize : c.card = Fintype.card β - s.card := by omega
  have s_le : s.card ≤ Fintype.card β := by omega
  have c_le : Fintype.card β - s.card ≤ Fintype.card δ := commonSize ▸ card_le_univ c
  rw [minorProfile, if_pos ⟨s_le, c_le⟩]
  let cols : (Fin (Fintype.card β - s.card) ⊕ ↥s) ≃ ↥(c.disjSum s) :=
    ((Finset.equivFinOfCardEq commonSize).symm.sumCongr (Equiv.refl ↥s)).trans (disjSumColumns c s)
  rw [← matchingPermanent_reindex _ (Equiv.refl β) cols]
  congr 1
  funext i j
  cases j with
  | inl j => exact ones i ((Finset.equivFinOfCardEq commonSize).symm j).val
  | inr j => rfl

private theorem sum_by_profile (A : β → (δ ⊕ ε) → ℤ)
    (ones : ∀ i j, A i (Sum.inl j) = 1) :
    (∑ u : Finset (δ ⊕ ε), |matchingPermanent (fun i (j : ↥u) => A i j.val)|) =
      ∑ s : Finset ε, ((Fintype.card δ).choose (Fintype.card β - s.card) : ℤ) *
        |minorProfile (Fintype.card δ) (fun i j => A i (Sum.inr j)) s| := by
  classical
  let alphabet := Finset.sumEquiv.toEquiv.trans (Equiv.prodComm (Finset δ) (Finset ε))
  calc
    _ = ∑ p : Finset ε × Finset δ,
          |matchingPermanent (fun i (j : ↥(p.2.disjSum p.1)) => A i j.val)| := by
      apply Fintype.sum_equiv alphabet
      intro u
      change |matchingPermanent (fun i (j : ↥u) => A i j.val)| =
        |matchingPermanent (fun i (j : ↥(u.toLeft.disjSum u.toRight)) => A i j.val)|
      rw [Finset.toLeft_disjSum_toRight]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      let q := minorProfile (Fintype.card δ) (fun i j => A i (Sum.inr j)) s
      have term (c : Finset δ) :
          |matchingPermanent (fun i (j : ↥(c.disjSum s)) => A i j.val)| =
            if c.card + s.card = Fintype.card β then |q| else 0 := by
        split_ifs with size
        · rw [matchingPermanent_disjSum_eq_profile A ones c s size]
        · rw [matchingPermanent_eq_zero_of_card_ne]
          · exact abs_zero
          · rw [Fintype.card_coe, Finset.card_disjSum]
            exact Ne.symm size
      simp_rw [term]
      by_cases fits : s.card ≤ Fintype.card β
      · have filterEq :
            (univ.filter fun c : Finset δ => c.card + s.card = Fintype.card β) =
              (univ : Finset δ).powersetCard (Fintype.card β - s.card) := by
          ext c
          simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          omega
        rw [← Finset.sum_filter, filterEq]
        simp [Finset.card_powersetCard, q]
      · have never (c : Finset δ) : c.card + s.card ≠ Fintype.card β := by omega
        simp [never, minorProfile, fits]

/-- The enumeration's pruning bound: weight each active-set minor by the
number of ways to choose the remaining common columns of the suffix. -/
theorem matchingPermanent_profileBound (A : (α ⊕ β) → (δ ⊕ ε) → ℤ)
    (entry : ∀ i j, |A (Sum.inl i) j| ≤ 1)
    (ones : ∀ i j, A (Sum.inr i) (Sum.inl j) = 1) :
    |matchingPermanent A| ≤ ((Fintype.card α).factorial : ℤ) *
      ∑ s : Finset ε, ((Fintype.card δ).choose (Fintype.card β - s.card) : ℤ) *
        |minorProfile (Fintype.card δ) (fun i j => A (Sum.inr i) (Sum.inr j)) s| := by
  apply (matchingPermanent_suffixBound A entry).trans
  rw [sum_by_profile _ ones]

/-- In a matrix with positive entries below the diagonal, the first `p`
columns of the bottom `r` rows are all ones. Their minors justify the
exact binomial pruning bound used by the enumeration. -/
theorem permanent_profileBound {p r : ℕ} (A : Matrix (Fin (p + r)) (Fin (p + r)) ℤ)
    (sign : IsSign A) (shape : PositiveBelowDiagonal A) :
    |A.permanent| ≤ (p.factorial : ℤ) *
      ∑ s : Finset (Fin r), (p.choose (r - s.card) : ℤ) *
        |minorProfile p (fun i j => A (Fin.natAdd p i) (Fin.natAdd p j)) s| := by
  let split := finSumFinEquiv (m := p) (n := r)
  have rows : ∀ (i : Fin p) (j : Fin p ⊕ Fin r), |A (split (Sum.inl i)) (split j)| ≤ 1 := by
    intro i j
    rcases sign (split (Sum.inl i)) (split j) with h | h <;> simp [h]
  have common : ∀ (i : Fin r) (j : Fin p), A (split (Sum.inr i)) (split (Sum.inl j)) = 1 := by
    intro i j
    apply shape
    change (Fin.castAdd r j : Fin (p + r)) < Fin.natAdd p i
    change j.val < p + i.val
    omega
  have bound := matchingPermanent_profileBound (fun i j => A (split i) (split j)) rows common
  rw [matchingPermanent_reindex A split split, matchingPermanent_square] at bound
  simpa only [Fintype.card_fin, split, finSumFinEquiv_apply_right] using bound

end

end NLA.AC12

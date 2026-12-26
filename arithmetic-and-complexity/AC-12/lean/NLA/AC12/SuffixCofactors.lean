import NLA.AC12.SuffixProfile
import NLA.AC12.Terminal

open Finset

set_option autoImplicit false

namespace NLA.AC12

section

variable {β δ ε : Type} [Fintype β] [Fintype δ] [Fintype ε]
variable [DecidableEq β] [DecidableEq δ] [DecidableEq ε]

/-- Omitting one column gives the suffix minor of all remaining active
columns. Omitting a common column retains every active column. -/
theorem matchingPermanent_cofactor_eq_profile (B : β → (δ ⊕ ε) → ℤ)
    (ones : ∀ i j, B i (Sum.inl j) = 1) (size : Fintype.card δ + Fintype.card ε = Fintype.card β + 1)
    (j : δ ⊕ ε) :
    matchingPermanent (fun i (k : {k // k ≠ j}) => B i k.val) =
      minorProfile (Fintype.card δ) (fun i k => B i (Sum.inr k)) (match j with
        | .inl _ => univ
        | .inr v => univ.erase v) := by
  let remaining := (univ : Finset (δ ⊕ ε)).erase j
  let e : {k // k ≠ j} ≃ ↥remaining := Equiv.subtypeEquivRight (fun k => by
    simp only [remaining, mem_erase, mem_univ, and_true])
  have reindex := matchingPermanent_reindex (fun i (k : ↥remaining) => B i k.val) (Equiv.refl β) e
  change (matchingPermanent fun i (k : {k // k ≠ j}) => B i k.val) = _ at reindex
  rw [reindex]
  have hcard : remaining.card = Fintype.card β := by
    simp [remaining, card_erase_of_mem (mem_univ j), size]
  have eqProfile := matchingPermanent_disjSum_eq_profile B ones remaining.toLeft remaining.toRight
    (by simpa only [← card_disjSum, toLeft_disjSum_toRight] using hcard)
  rw [toLeft_disjSum_toRight] at eqProfile
  rw [eqProfile]
  congr 1
  ext k
  simp only [mem_toRight, remaining, mem_erase, mem_univ, and_true]
  cases j <;> simp

end

/-- The exact integer upper bound used to discard a suffix. -/
def pruningBound {r : ℕ} (p : ℕ) (q : Finset (Fin r) → ℤ) : ℤ :=
  (p.factorial : ℤ) * ∑ s : Finset (Fin r), (p.choose (r - s.card) : ℤ) * |q s|

/-- No matrix with the sought magnitude can have a suffix pruned by the
algorithm's exact strict inequality. This holds even for a negative permanent. -/
theorem pruningBound_of_permanentMagnitude {p r target : ℕ}
    (A : Matrix (Fin (p + r)) (Fin (p + r)) ℤ) (sign : IsSign A)
    (shape : PositiveBelowDiagonal A) (hit : A.permanent.natAbs = target) :
    (target : ℤ) ≤ pruningBound p (minorProfile p
      (fun i j : Fin r => A (Fin.natAdd p i) (Fin.natAdd p j))) := by
  rw [← hit, Int.natCast_natAbs]
  exact permanent_profileBound A sign shape

end NLA.AC12

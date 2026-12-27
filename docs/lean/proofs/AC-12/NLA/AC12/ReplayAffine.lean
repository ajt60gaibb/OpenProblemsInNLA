import NLA.AC12.Coverage
import NLA.AC12.PrefixPruning

open Finset

set_option autoImplicit false

namespace NLA.AC12

section

variable {ε : Type} [DecidableEq ε] [Fintype ε]

def updateConstant (m r : ℕ) (q : Finset ε → ℤ) (s : Finset (Option ε)) : ℤ :=
  if s.card ≤ r + 1 ∧ r + 1 - s.card ≤ m then (r + 1 - s.card : ℕ) * q (oldActive s)
  else 0

def updateCoefficient (m r : ℕ) (q : Finset ε → ℤ) (s : Finset (Option ε)) (j : Option ε) : ℤ :=
  if (s.card ≤ r + 1 ∧ r + 1 - s.card ≤ m) ∧ j ∈ s then
    match j with
    | none => q (oldActive s)
    | some i => q ((oldActive s).erase i)
  else 0

/-- A stored-coordinate update is affine in the new row signs. -/
theorem updateProfile_affine (m r : ℕ) (q : Finset ε → ℤ) (signs : Option ε → ℤ)
    (s : Finset (Option ε)) : updateProfile m r q signs s =
      updateConstant m r q s + ∑ j, updateCoefficient m r q s j * signs j := by
  by_cases h : s.card ≤ r + 1 ∧ r + 1 - s.card ≤ m
  · simp only [updateProfile, updateConstant, updateCoefficient, h, true_and, if_true]
    rw [Fintype.sum_option]
    have old : (∑ j : ε, (if some j ∈ s then q ((oldActive s).erase j) else 0) * signs (some j)) =
        ∑ j ∈ oldActive s, signs (some j) * q ((oldActive s).erase j) := by
      simp only [oldActive, sum_filter]
      apply sum_congr rfl
      intro i _
      split <;> simp [mul_comm]
    rw [old]
    by_cases hn : none ∈ s <;> simp [hn, add_mul, mul_comm, add_assoc]
  · simp only [updateProfile, updateConstant, updateCoefficient, h, false_and, if_false, zero_mul,
      sum_const_zero, add_zero]

end

/-- This bound rules out all completions of the fixed signs at once. The
remaining signs enter every profile coordinate with its affine coefficients. -/
theorem pruningBound_le_partialSigns {r : ℕ} (m : ℕ) (q : Finset (Fin r) → ℤ)
    (signs : Option (Fin r) → ℤ) (remaining : Finset (Option (Fin r)))
    (bounded : ∀ j ∈ remaining, |signs j| ≤ 1) :
    pruningBound m (appendProfile m q signs) ≤ (m.factorial : ℤ) *
      ∑ s : Finset (Fin (r + 1)), (m.choose (r + 1 - s.card) : ℤ) *
        (|updateConstant m r q (s.map finSuccEquivLast.toEmbedding) +
          ∑ j ∈ univ \ remaining,
            updateCoefficient m r q (s.map finSuccEquivLast.toEmbedding) j * signs j| +
          ∑ j ∈ remaining, |updateCoefficient m r q (s.map finSuccEquivLast.toEmbedding) j|) := by
  let encode (s : Finset (Fin (r + 1))) := s.map finSuccEquivLast.toEmbedding
  let coef s j := updateCoefficient m r q (encode s) j
  let current s := updateConstant m r q (encode s) + ∑ j ∈ univ \ remaining, coef s j * signs j
  have decomposition (s : Finset (Fin (r + 1))) :
      appendProfile m q signs s = current s + ∑ j ∈ remaining, coef s j * signs j := by
    change updateProfile m r q signs (encode s) = _
    rw [updateProfile_affine]
    change updateConstant m r q (encode s) + (∑ j, coef s j * signs j) =
      (updateConstant m r q (encode s) + ∑ j ∈ univ \ remaining, coef s j * signs j) +
        ∑ j ∈ remaining, coef s j * signs j
    rw [add_assoc]
    congr 1
    rw [sum_sdiff (subset_univ remaining)]
  unfold pruningBound
  simp_rw [decomposition]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply weighted_tailBound univ remaining _ current coef signs (by intro s _; positivity) bounded

#assert_trust kernel pruningBound_le_partialSigns

end NLA.AC12

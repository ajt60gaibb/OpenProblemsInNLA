import NLA.AC12.SignedSum

open Finset

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.AC12

/-- Subset sums of a list, with each occurrence available once. -/
private def subsetSums : List ℕ → Finset ℕ
  | [] => {0}
  | a :: tail =>
      let sums := subsetSums tail
      sums ∪ sums.image (a + ·)

/-- A bit at position s represents an attainable subset sum s. -/
def subsetBits : List ℕ → ℕ
  | [] => 1
  | a :: tail =>
      let bits := subsetBits tail
      bits ||| (bits <<< a)

private theorem testBit_subsetBits (weights : List ℕ) (s : ℕ) :
    (subsetBits weights).testBit s = true ↔ s ∈ subsetSums weights := by
  induction weights generalizing s with
  | nil => simp [subsetBits, subsetSums, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons a tail ih =>
      rw [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, ih, subsetSums, mem_union, mem_image]
      constructor
      · rintro (h | ⟨hle, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨s - a, h, by omega⟩
      · rintro (h | ⟨u, hu, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, by simpa using hu⟩

private theorem signedSum_iff (n : ℕ) (a : Fin n → ℕ) (t : ℤ) :
    hasSignedSum n (fun j => (a j : ℤ)) t = true ↔
      ∃ s ∈ subsetSums (List.ofFn a), t = (List.ofFn a).sum - 2 * (s : ℤ) := by
  induction n generalizing t with
  | zero =>
      simp [hasSignedSum, subsetSums]
  | succ n ih =>
      rw [hasSignedSum, Bool.or_eq_true, ih, ih, List.ofFn_succ]
      simp only [List.sum_cons, Nat.cast_add, subsetSums, mem_union, mem_image]
      constructor
      · rintro (⟨s, hs, ht⟩ | ⟨s, hs, ht⟩)
        · exact ⟨s, Or.inl hs, by omega⟩
        · refine ⟨a 0 + s, Or.inr ⟨s, hs, rfl⟩, ?_⟩
          simp only [Nat.cast_add]
          omega
      · rintro ⟨s, hs | ⟨u, hu, rfl⟩, ht⟩
        · exact Or.inl ⟨s, hs, by omega⟩
        · right
          refine ⟨u, hu, ?_⟩
          simp only [Nat.cast_add] at ht
          omega

/-- Check the target by shifting and joining subset-sum bitsets. -/
def checkProfile (weights : List ℕ) (target : ℤ) : Bool :=
  let difference := (weights.sum : ℤ) - target
  if difference ≥ 0 ∧ difference % 2 = 0 then
    (subsetBits weights).testBit (difference / 2).toNat
  else false

theorem checkProfile_eq_hasSignedSum (n : ℕ) (a : Fin n → ℕ) (target : ℤ) :
    checkProfile (List.ofFn a) target = hasSignedSum n (fun j => (a j : ℤ)) target := by
  rw [Bool.eq_iff_iff, signedSum_iff]
  dsimp only [checkProfile]
  split
  · rename_i h
    rw [testBit_subsetBits]
    constructor
    · intro hm
      refine ⟨_, hm, ?_⟩
      omega
    · rintro ⟨s, hs, heq⟩
      have : (((List.ofFn a).sum : ℤ) - target) / 2 = s := by omega
      rw [this]
      simpa using hs
  · rename_i h
    constructor
    · simp
    · rintro ⟨s, _, heq⟩
      exact (h (by omega)).elim

#assert_trust kernel checkProfile_eq_hasSignedSum

end NLA.AC12

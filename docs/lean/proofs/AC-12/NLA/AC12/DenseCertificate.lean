import NLA.AC12.DenseReplay
import NLA.AC12.Representatives

open Finset

set_option autoImplicit false

namespace NLA.AC12

def movedBit {r : ℕ} (π : Equiv.Perm (Fin r)) (i : ℕ) : ℕ :=
  if hi : i < r then (π ⟨i, hi⟩).val else 0

def permuteMask {r : ℕ} (π : Equiv.Perm (Fin r)) (mask : ℕ) : ℕ :=
  (mask.bitIndices.map fun i => 2 ^ movedBit π i).sum

theorem permuteMask_eq_subsetMask_map {r mask : ℕ} (h : mask < 2 ^ r) (π : Equiv.Perm (Fin r)) :
    permuteMask π mask = subsetMask ((maskSubset r mask).map π.toEmbedding) := by
  rw [permuteMask, ← sum_maskSubset h, subsetMask, sum_map]
  apply sum_congr rfl
  intro i _
  simp [movedBit, i.isLt]

def agreesUnder {r : ℕ} (q stored : ℕ → ℤ) (π : Equiv.Perm (Fin r)) : Bool :=
  (List.range (2 ^ r)).all fun mask => q mask == stored (permuteMask π mask)

theorem readDense_eq_relabel_of_agrees {r : ℕ} (q stored : ℕ → ℤ) (π : Equiv.Perm (Fin r))
    (checked : agreesUnder q stored π = true) :
    (fun s : Finset (Fin r) => readDense q s) = relabelProfile (readDense stored) π := by
  funext s
  have small := subsetMask_lt s
  have member : subsetMask s ∈ List.range (2 ^ r) := List.mem_range.mpr small
  have exactValue := of_decide_eq_true (List.all_eq_true.mp checked _ member)
  simpa only [readDense, relabelProfile, permuteMask_eq_subsetMask_map small π, maskSubset_subsetMask]
    using exactValue

/-- Check one extension. For a skipped state the exact pruning bound is
enough. For a kept state compare every coordinate to the supplied entry. -/
def acceptExtension (r m target row : ℕ) (q stored : ℕ → ℤ) (π : Equiv.Perm (Fin (r + 1))) : Bool :=
  let next := denseUpdate r m q row
  if densePruningBound (r + 1) m next < (target : ℤ) then true
  else agreesUnder next stored π

theorem acceptedExtension_eq_relabel (r m target row : ℕ) (q stored : ℕ → ℤ)
    (π : Equiv.Perm (Fin (r + 1))) (accepted : acceptExtension r m target row q stored π = true)
    (keep : (target : ℤ) ≤ pruningBound m (appendProfile m (readDense q) (rowSigns r row))) :
    appendProfile m (readDense q) (rowSigns r row) = relabelProfile (readDense stored) π := by
  have denseKeep : (target : ℤ) ≤ densePruningBound (r + 1) m (denseUpdate r m q row) := by
    rw [densePruningBound_eq_pruningBound, readDense_denseUpdate]
    exact keep
  rw [acceptExtension, if_neg denseKeep.not_gt] at accepted
  rw [← readDense_denseUpdate]
  exact readDense_eq_relabel_of_agrees _ _ _ accepted

#assert_trust kernel acceptedExtension_eq_relabel

def arrayValue (entry : Array ℤ) (mask : ℕ) : ℤ := entry[mask]?.getD 0

def arrayLayer (r : ℕ) (entries : Array (Array ℤ)) : Set (Finset (Fin r) → ℤ) :=
  fun q => ∃ entry ∈ entries, q = readDense (arrayValue entry)

def permOfSwaps {r : ℕ} : List (Fin r × Fin r) → Equiv.Perm (Fin r)
  | [] => Equiv.refl _
  | (i, j) :: tail => (Equiv.swap i j).trans (permOfSwaps tail)

structure SuccessorWitness (r : ℕ) where
  index : ℕ
  swaps : List (Fin r × Fin r)

def checkWitness (r m target row : ℕ) (input : Array ℤ) (output : Array (Array ℤ))
    (witness : Option (SuccessorWitness (r + 1))) : Bool :=
  let candidate := witness.bind fun w => output[w.index]?.map fun entry => (entry, permOfSwaps w.swaps)
  match candidate with
  | some (entry, perm) => acceptExtension r m target row (arrayValue input) (arrayValue entry) perm
  | none => decide (densePruningBound (r + 1) m (denseUpdate r m (arrayValue input) row) < (target : ℤ))

theorem checkWitness_sound (r m target row : ℕ) (input : Array ℤ) (output : Array (Array ℤ))
    (witness : Option (SuccessorWitness (r + 1)))
    (checked : checkWitness r m target row input output witness = true)
    (keep : (target : ℤ) ≤ pruningBound m (appendProfile m (readDense (arrayValue input)) (rowSigns r row))) :
    appendProfile m (readDense (arrayValue input)) (rowSigns r row) ∈ represented (arrayLayer (r + 1) output) := by
  have denseKeep : (target : ℤ) ≤ densePruningBound (r + 1) m (denseUpdate r m (arrayValue input) row) := by
    rw [densePruningBound_eq_pruningBound, readDense_denseUpdate]
    exact keep
  cases witness with
  | none => exact (denseKeep.not_gt (of_decide_eq_true checked)).elim
  | some w =>
      cases chosen : output[w.index]? with
      | none =>
          rw [checkWitness, Option.bind_some, chosen] at checked
          exact (denseKeep.not_gt (of_decide_eq_true checked)).elim
      | some next =>
          rw [checkWitness, Option.bind_some, chosen] at checked
          refine ⟨readDense (arrayValue next), ⟨next, Array.mem_iff_getElem?.mpr ⟨_, chosen⟩, rfl⟩,
            permOfSwaps w.swaps, ?_⟩
          exact acceptedExtension_eq_relabel _ _ _ _ _ _ _ checked keep

def checkLayer (r m target : ℕ) (input output : Array (Array ℤ))
    (choices : Array (Array (Option (SuccessorWitness (r + 1))))) : Bool :=
  (List.range input.size).all fun i => (List.range (2 ^ (r + 1))).all fun row =>
    checkWitness r m target row (input[i]?.getD #[]) output
      ((choices[i]?.getD #[])[row]?.getD none)

theorem checkLayer_sound (r m target : ℕ) (input output : Array (Array ℤ))
    (choices : Array (Array (Option (SuccessorWitness (r + 1)))))
    (checked : checkLayer r m target input output choices = true)
    {q : Finset (Fin r) → ℤ} (member : q ∈ arrayLayer r input) (signs : Option (Fin r) → ℤ)
    (allowed : ∀ j, signs j = -1 ∨ signs j = 1)
    (keep : (target : ℤ) ≤ pruningBound m (appendProfile m q signs)) :
    appendProfile m q signs ∈ represented (arrayLayer (r + 1) output) := by
  obtain ⟨entry, inTable, rfl⟩ := member
  obtain ⟨i, slot⟩ := Array.mem_iff_getElem?.mp inTable
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp slot
  obtain ⟨row, hr, rfl⟩ := exists_rowSigns signs allowed
  have loc := List.all_eq_true.mp (List.all_eq_true.mp checked i (List.mem_range.mpr hi))
    row (List.mem_range.mpr hr)
  rw [slot] at loc
  exact checkWitness_sound _ _ _ _ _ _ _ loc keep

#assert_trust kernel checkLayer_sound

end NLA.AC12

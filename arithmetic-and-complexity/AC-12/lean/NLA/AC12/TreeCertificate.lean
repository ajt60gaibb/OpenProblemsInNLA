import NLA.AC12.SignTree
import NLA.AC12.DenseCertificate

set_option autoImplicit false

namespace NLA.AC12

inductive ExtensionLeaf (r : ℕ) : Type
  | pruned
  | finished (witness : Option (SuccessorWitness (r + 1)))

/-- A finished leaf fixes all signs. A pruned leaf checks an upper bound for
every completion of the partial row. -/
def checkExtensionLeaf (r m target : ℕ) (input : Array ℤ) (output : Array (Array ℤ))
    (bound : ℕ → ℕ → ℤ) (fixed row : ℕ) (leaf : ExtensionLeaf r) : Bool :=
  match leaf with
  | .pruned => decide (bound fixed row < (target : ℤ))
  | .finished witness =>
      (fixed == 2 ^ (r + 1) - 1) && checkWitness r m target (row % 2 ^ (r + 1)) input output witness

theorem checkExtensionTree_sound (r m target : ℕ) (input : Array ℤ) (output : Array (Array ℤ))
    (bound : ℕ → ℕ → ℤ)
    (boundSound : ∀ fixed row completed, row &&& fixed = completed &&& fixed →
      pruningBound m (appendProfile m (readDense (arrayValue input)) (rowSigns r completed)) ≤ bound fixed row)
    (tree : SignTree (ExtensionLeaf r))
    (accepted : tree.check (checkExtensionLeaf r m target input output bound) 0 0 = true)
    (signs : Option (Fin r) → ℤ) (allowed : ∀ j, signs j = -1 ∨ signs j = 1)
    (keep : (target : ℤ) ≤ pruningBound m (appendProfile m (readDense (arrayValue input)) signs)) :
    appendProfile m (readDense (arrayValue input)) signs ∈ represented (arrayLayer (r + 1) output) := by
  obtain ⟨signMask, bounded, rfl⟩ := exists_rowSigns signs allowed
  let next completed := appendProfile m (readDense (arrayValue input)) (rowSigns r completed)
  let property completed := completed < 2 ^ (r + 1) →
    (target : ℤ) ≤ pruningBound m (next completed) → next completed ∈ represented (arrayLayer (r + 1) output)
  have leafSound : ∀ fixed row leaf, checkExtensionLeaf r m target input output bound fixed row leaf = true →
      ∀ completed, row &&& fixed = completed &&& fixed → property completed := by
    intro fixed row leaf checked completed agreement completeSize keepIt
    cases leaf with
    | pruned =>
        exact (keepIt.not_gt ((boundSound _ _ _ agreement).trans_lt (of_decide_eq_true checked))).elim
    | finished witness =>
        obtain ⟨full, terminal⟩ := Bool.and_eq_true_iff.mp checked
        have full : fixed = 2 ^ (r + 1) - 1 := eq_of_beq full
        subst fixed
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_of_lt_two_pow completeSize] at agreement
        rw [agreement] at terminal
        exact checkWitness_sound _ _ _ _ _ _ _ terminal keepIt
  exact tree.check_sound _ property leafSound 0 0 accepted signMask (by simp) bounded keep

def checkTreeLayer (r m target : ℕ) (input output : Array (Array ℤ))
    (bound : (ℕ → ℤ) → ℕ → ℕ → ℤ) (trees : Array (SignTree (ExtensionLeaf r))) : Bool :=
  (List.range input.size).all fun i =>
    let entry := input[i]?.getD #[]
    match trees[i]? with
    | none => false
    | some tree => tree.check (checkExtensionLeaf r m target entry output (bound (arrayValue entry))) 0 0

theorem checkTreeLayer_sound (r m target : ℕ) (input output : Array (Array ℤ))
    (bound : (ℕ → ℤ) → ℕ → ℕ → ℤ)
    (boundSound : ∀ entry : ℕ → ℤ, ∀ fixed row completed, row &&& fixed = completed &&& fixed →
      pruningBound m (appendProfile m (readDense entry) (rowSigns r completed)) ≤ bound entry fixed row)
    (trees : Array (SignTree (ExtensionLeaf r)))
    (accepted : checkTreeLayer r m target input output bound trees = true)
    {q : Finset (Fin r) → ℤ} (member : q ∈ arrayLayer r input) (signs : Option (Fin r) → ℤ)
    (allowed : ∀ j, signs j = -1 ∨ signs j = 1)
    (keep : (target : ℤ) ≤ pruningBound m (appendProfile m q signs)) :
    appendProfile m q signs ∈ represented (arrayLayer (r + 1) output) := by
  obtain ⟨entry, inTable, rfl⟩ := member
  obtain ⟨i, source⟩ := Array.mem_iff_getElem?.mp inTable
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp source
  have checkedAt := List.all_eq_true.mp accepted i (List.mem_range.mpr hi)
  rw [source] at checkedAt
  cases selected : trees[i]? with
  | none => simp [selected] at checkedAt
  | some tree =>
      rw [selected] at checkedAt
      exact checkExtensionTree_sound r m target entry output (bound (arrayValue entry))
        (boundSound (arrayValue entry)) tree checkedAt signs allowed keep

#assert_trust kernel checkExtensionTree_sound
#assert_trust kernel checkTreeLayer_sound

end NLA.AC12

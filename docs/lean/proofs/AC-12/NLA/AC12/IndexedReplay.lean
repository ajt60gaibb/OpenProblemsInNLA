import NLA.AC12.TreeReplay

set_option autoImplicit false

namespace NLA.AC12

/-- A balanced lookup table can be expressed by many small terms. Paths use
least-significant-bit first, with a final one marking the leaf position. -/
inductive ReplayIndex (α : Type) where
  | empty
  | leaf (value : α)
  | branch (zero one : ReplayIndex α)

namespace ReplayIndex

def get? {α : Type} : ReplayIndex α → ℕ → Option α
  | .empty, _ => none
  | .leaf value, path => if path == 1 then some value else none
  | .branch zero one, path =>
      if path % 2 == 0 then zero.get? (path / 2) else one.get? (path / 2)

def All {α : Type} (p : α → Prop) : ReplayIndex α → Prop
  | .empty => True
  | .leaf value => p value
  | .branch zero one => All p zero ∧ All p one

theorem all_of_get? {α : Type} {p : α → Prop} {index : ReplayIndex α} (ok : index.All p)
    {path : ℕ} {value : α} (found : index.get? path = some value) : p value := by
  induction index generalizing path with
  | empty => simp [get?] at found
  | leaf entry =>
      by_cases h : path = 1
      · simp [get?, h] at found
        simpa [All, found] using ok
      · simp [get?, h] at found
  | branch zero one ihZero ihOne =>
      by_cases bit : path % 2 = 0
      · exact ihZero ok.1 (by simpa [get?, bit] using found)
      · exact ihOne ok.2 (by simpa [get?, bit] using found)

end ReplayIndex

def indexLayer {Entry : Type} (r : ℕ) (read : Entry → ℕ → ℤ) (table : ReplayIndex Entry) : Set (Finset (Fin r) → ℤ) :=
  fun q => ∃ path entry, table.get? path = some entry ∧ q = readDense (read entry)

/-- Read one signed 24-bit word from a radix-encoded row. The lookup semantics
define the table in the replay theorem. No property of the producer is assumed. -/
def packedValue (entry : ℕ) (mask : ℕ) : ℤ :=
  let digit := (entry / 16777216 ^ mask) % 16777216
  if digit < 8388608 then (digit : ℤ) else (digit : ℤ) - 16777216

inductive IndexedLeaf (r : ℕ) where
  | pruned
  | successor (path : ℕ) (swaps : List (Fin (r + 1) × Fin (r + 1)))

/-- For a supplied successor, compare just the extension and its representative.
The transition theorem already assumes the extension survives pruning. -/
def checkIndexedLeaf {Entry : Type} (r m target : ℕ) (read : Entry → ℕ → ℤ)
    (input : Entry) (output : ReplayIndex Entry)
    (bound : ℕ → ℕ → ℤ) (fixed row : ℕ) : IndexedLeaf r → Bool
  | .pruned => decide (bound fixed row < (target : ℤ))
  | .successor path swaps =>
      (fixed == 2 ^ (r + 1) - 1) &&
        match output.get? path with
        | none => false
        | some entry => agreesUnder
            (denseUpdate r m (read input) (row % 2 ^ (r + 1))) (read entry) (permOfSwaps swaps)

def IndexParentClosed {Entry : Type} (r m target : ℕ) (read : Entry → ℕ → ℤ)
    (input : Entry) (output : ReplayIndex Entry) : Prop :=
  ∀ signs : Option (Fin r) → ℤ, (∀ j, signs j = -1 ∨ signs j = 1) →
    let next := appendProfile m (readDense (read input)) signs
    (target : ℤ) ≤ pruningBound m next → next ∈ represented (indexLayer (r + 1) read output)

def checkIndexedParent {Entry : Type} (r m target : ℕ) (read : Entry → ℕ → ℤ)
    (input : Entry) (output : ReplayIndex Entry)
    (tree : SignTree (IndexedLeaf r)) : Bool :=
  tree.check (checkIndexedLeaf r m target read input output (treeReplayBound r m (read input))) 0 0

theorem checkIndexedParent_sound {Entry : Type} (r m target : ℕ) (read : Entry → ℕ → ℤ)
    (input : Entry) (output : ReplayIndex Entry)
    (tree : SignTree (IndexedLeaf r)) (checked : checkIndexedParent r m target read input output tree = true) :
    IndexParentClosed r m target read input output := by
  intro signs allowed
  dsimp only
  intro keep
  obtain ⟨signMask, bounded, rfl⟩ := exists_rowSigns signs allowed
  let next completed := appendProfile m (readDense (read input)) (rowSigns r completed)
  let property completed := completed < 2 ^ (r + 1) → (target : ℤ) ≤ pruningBound m (next completed) →
    next completed ∈ represented (indexLayer (r + 1) read output)
  have leafSound : ∀ fixed row leaf,
      checkIndexedLeaf r m target read input output (treeReplayBound r m (read input)) fixed row leaf = true →
      ∀ completed, row &&& fixed = completed &&& fixed → property completed := by
    intro fixed row leaf accepted completed agreement small keepCompleted
    cases leaf with
    | pruned =>
        have upper := pruningBound_le_evalDensePrefixTerms r m (read input) fixed row completed agreement
        exact (keepCompleted.not_gt (upper.trans_lt (of_decide_eq_true accepted))).elim
    | successor path swaps =>
        rw [checkIndexedLeaf] at accepted
        obtain ⟨full, matchesEntry⟩ := Bool.and_eq_true_iff.mp accepted
        have full : fixed = 2 ^ (r + 1) - 1 := eq_of_beq full
        subst fixed
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_of_lt_two_pow small] at agreement
        cases found : output.get? path with
        | none => simp [found] at matchesEntry
        | some entry =>
            rw [found, agreement] at matchesEntry
            refine ⟨readDense (read entry), ⟨path, entry, found, rfl⟩, permOfSwaps swaps, ?_⟩
            change appendProfile m (readDense (read input)) (rowSigns r completed) = _
            rw [← readDense_denseUpdate]
            exact readDense_eq_relabel_of_agrees _ _ _ matchesEntry
  exact tree.check_sound _ property leafSound 0 0 checked signMask (by simp) bounded keep

theorem closed_of_indexed_parents {Entry : Type} (r m target : ℕ) (read : Entry → ℕ → ℤ)
    (input output : ReplayIndex Entry)
    (checked : input.All (fun entry => IndexParentClosed r m target read entry output))
    {q : Finset (Fin r) → ℤ} (member : q ∈ indexLayer r read input) (signs : Option (Fin r) → ℤ)
    (allowed : ∀ j, signs j = -1 ∨ signs j = 1)
    (keep : (target : ℤ) ≤ pruningBound m (appendProfile m q signs)) :
    appendProfile m q signs ∈ represented (indexLayer (r + 1) read output) := by
  obtain ⟨path, entry, found, rfl⟩ := member
  exact input.all_of_get? checked found signs allowed keep

#assert_trust kernel checkIndexedParent_sound
#assert_trust kernel closed_of_indexed_parents

end NLA.AC12

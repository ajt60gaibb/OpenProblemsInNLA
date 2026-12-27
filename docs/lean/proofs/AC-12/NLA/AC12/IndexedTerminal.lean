import NLA.AC12.IndexedReplay

set_option autoImplicit false
set_option maxRecDepth 6000

namespace NLA.AC12

namespace ReplayIndex

def toList {α : Type} : ReplayIndex α → List α
  | .empty => []
  | .leaf entry => [entry]
  | .branch zero one => zero.toList ++ one.toList

theorem mem_toList_of_get? {α : Type} {index : ReplayIndex α} {path : ℕ} {entry : α}
    (found : index.get? path = some entry) : entry ∈ index.toList := by
  induction index generalizing path with
  | empty => simp [get?] at found
  | leaf value =>
      by_cases h : path = 1 <;> simp [get?, h] at found
      simp [toList, found]
  | branch zero one ihZero ihOne =>
      by_cases bit : path % 2 = 0
      · exact List.mem_append_left _ (ihZero (by simpa [get?, bit] using found))
      · exact List.mem_append_right _ (ihOne (by simpa [get?, bit] using found))

theorem list_all_of_all {α : Type} {test : α → Bool} {index : ReplayIndex α}
    (checked : index.All (fun entry => test entry = true)) : index.toList.all test = true := by
  induction index with
  | empty => rfl
  | leaf entry => simpa [toList, All] using checked
  | branch zero one ihZero ihOne =>
      simp [toList, ihZero checked.1, ihOne checked.2]

end ReplayIndex

def CofactorMatch (profiles : ReplayIndex (List ℕ)) (q : Finset (Fin 10) → ℤ) : Prop :=
  ∃ (weights : Fin 11 → ℕ) (perm : Equiv.Perm (Fin 11)),
    List.ofFn weights ∈ profiles.toList ∧
      ∀ j, (q (cofactorMask (terminalColumn.symm (perm j)))).natAbs = 128 * weights j

def checkTerminalAt (profiles : ReplayIndex (List ℕ)) (q : ℕ → ℤ) (path : ℕ) : Bool :=
  let values := cofactorMagnitudes q
  values.all (fun value => decide (128 ∣ value)) && profiles.get? path == some (normalizedMagnitudes values)

theorem checkTerminalAt_sound (profiles : ReplayIndex (List ℕ)) (q : ℕ → ℤ) (path : ℕ)
    (checked : checkTerminalAt profiles q path = true) : CofactorMatch profiles (readDense q) := by
  unfold checkTerminalAt at checked
  dsimp only at checked
  rw [normalizedMagnitudes_eq_terminalProfile, cofactorMagnitudes_eq, List.all_map] at checked
  obtain ⟨divisibility, matched⟩ := Bool.and_eq_true_iff.mp checked
  let permutation := Equiv.ofBijective (orderedCofactor q) (orderedCofactor_surjective q).bijective_of_finite
  refine ⟨fun j => cofactorMagnitude q (orderedCofactor q j) / 128, permutation,
    ReplayIndex.mem_toList_of_get? (eq_of_beq matched), fun j => ?_⟩
  let k := orderedCofactor q j
  have divides : 128 ∣ cofactorMagnitude q k :=
    of_decide_eq_true (List.all_eq_true.mp divisibility k (by simp))
  change cofactorMagnitude q k = 128 * (cofactorMagnitude q k / 128)
  rw [mul_comm, Nat.div_mul_cancel divides]

/-- The last extension needs only its sorted cofactor magnitudes. Its
certificate can point directly into the checked terminal profile index. -/
inductive TerminalLeaf where
  | pruned
  | profile (path : ℕ)

def checkIndexedTerminalLeaf {Entry : Type} (read : Entry → ℕ → ℤ) (input : Entry) (profiles : ReplayIndex (List ℕ))
    (bound : ℕ → ℕ → ℤ) (fixed row : ℕ) : TerminalLeaf → Bool
  | .pruned => decide (bound fixed row < (2029568 : ℤ))
  | .profile path =>
      (fixed == 1023) && checkTerminalAt profiles (denseUpdate 9 1 (read input) (row % 1024)) path

def IndexTerminalClosed {Entry : Type} (read : Entry → ℕ → ℤ) (input : Entry) (profiles : ReplayIndex (List ℕ)) : Prop :=
  ∀ signs : Option (Fin 9) → ℤ, (∀ j, signs j = -1 ∨ signs j = 1) →
    let next := appendProfile 1 (readDense (read input)) signs
    (2029568 : ℤ) ≤ pruningBound 1 next → CofactorMatch profiles next

def checkIndexedTerminalParent {Entry : Type} (read : Entry → ℕ → ℤ) (input : Entry) (profiles : ReplayIndex (List ℕ))
    (tree : SignTree TerminalLeaf) : Bool :=
  tree.check (checkIndexedTerminalLeaf read input profiles (treeReplayBound 9 1 (read input))) 0 0

theorem checkIndexedTerminalParent_sound {Entry : Type} (read : Entry → ℕ → ℤ) (input : Entry) (profiles : ReplayIndex (List ℕ))
    (tree : SignTree TerminalLeaf) (checked : checkIndexedTerminalParent read input profiles tree = true) :
    IndexTerminalClosed read input profiles := by
  intro signs allowed
  dsimp only
  intro keep
  obtain ⟨signMask, bounded, rfl⟩ := exists_rowSigns signs allowed
  let next completed := appendProfile 1 (readDense (read input)) (rowSigns 9 completed)
  let property completed := completed < 1024 → (2029568 : ℤ) ≤ pruningBound 1 (next completed) →
    CofactorMatch profiles (next completed)
  have leafSound : ∀ fixed row leaf,
      checkIndexedTerminalLeaf read input profiles (treeReplayBound 9 1 (read input)) fixed row leaf = true →
      ∀ completed, row &&& fixed = completed &&& fixed → property completed := by
    intro fixed row leaf accepted completed agreement small keepCompleted
    cases leaf with
    | pruned =>
        have upper := pruningBound_le_evalDensePrefixTerms 9 1 (read input) fixed row completed agreement
        exact (keepCompleted.not_gt (upper.trans_lt (of_decide_eq_true accepted))).elim
    | profile path =>
        rw [checkIndexedTerminalLeaf] at accepted
        obtain ⟨full, matched⟩ := Bool.and_eq_true_iff.mp accepted
        have full : fixed = 1023 := eq_of_beq full
        subst fixed
        change row &&& (2 ^ 10 - 1) = completed &&& (2 ^ 10 - 1) at agreement
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_of_lt_two_pow small] at agreement
        rw [agreement] at matched
        change CofactorMatch profiles (appendProfile 1 (readDense (read input)) (rowSigns 9 completed))
        rw [← readDense_denseUpdate]
        exact checkTerminalAt_sound profiles _ path matched
  exact tree.check_sound _ property leafSound 0 0 checked signMask (by simp) bounded keep

/-- Indexed transitions need only cover suffix layers one through nine.
The last extension checks the first-row cofactor profiles directly. -/
theorem refute_of_indexed_replay {Entry : Type} (read : Entry → ℕ → ℤ)
    (table : ℕ → ReplayIndex Entry) (profiles : ReplayIndex (List ℕ))
    (baseEntry : Entry) (base : (table 1).get? 1 = some baseEntry)
    (baseValues : ∀ i : Fin 2, read baseEntry i.val = 1)
    (middle : ∀ r, 1 ≤ r → r < 9 → (table r).All
      (fun entry => IndexParentClosed r (11 - (r + 1)) 2029568 read entry (table (r + 1))))
    (terminal : (table 9).All (fun entry => IndexTerminalClosed read entry profiles))
    (exclusion : profiles.All (fun profile => (!checkProfile profile 15856) = true)) :
    ¬ OriginalConjecture := by
  let layer := fun r => indexLayer r read (table r)
  have initial : (fun _ => 1) ∈ represented (layer 1) := by
    apply represented_of_mem
    refine ⟨1, baseEntry, base, funext fun s => ?_⟩
    exact (baseValues ⟨subsetMask s, subsetMask_lt s⟩).symm
  have closed : TransitionClosed (fun r => represented (layer r)) 2029568 9 := by
    apply transitionClosed_represented
    intro r low high q member signs allowed keep
    exact closed_of_indexed_parents _ _ _ _ _ _ (middle r low (by omega)) member signs allowed keep
  apply refute_of_profiles profiles.toList (ReplayIndex.list_all_of_all exclusion)
  intro A sign shape bottom hit
  have old : suffixState A (by decide : 9 ≤ 11) ∈ represented (layer 9) :=
    suffixState_mem_of_transitionClosure _ _ _ (by decide) initial closed A sign shape bottom hit (by decide) le_rfl
  have successor : ∀ q ∈ layer 9, ∀ signs : Option (Fin 9) → ℤ, (∀ j, signs j = -1 ∨ signs j = 1) →
      (2029568 : ℤ) ≤ pruningBound 1 (appendProfile 1 q signs) → CofactorMatch profiles (appendProfile 1 q signs) := by
    rintro q ⟨path, entry, found, rfl⟩ signs allowed keep
    exact (table 9).all_of_get? terminal found signs allowed keep
  obtain ⟨entry, member, π, equal⟩ := old
  let signs := newRowSigns A (by decide : 9 + 1 ≤ 11)
  let original := signs ∘ π.optionCongr.symm
  have restored : original ∘ π.optionCongr = signs := funext fun j =>
    congrArg signs (π.optionCongr.symm_apply_apply j)
  have step : suffixState A (by decide : 10 ≤ 11) = appendProfile 1 (relabelProfile entry π) signs := by
    rw [← equal]
    exact suffixState_eq_appendProfile A (by decide : 9 + 1 ≤ 11) shape
  rw [← restored, appendProfile_relabel] at step
  have bound := suffixState_pruningBound A (by decide : 10 ≤ 11) sign shape hit
  rw [step, pruningBound_relabel] at bound
  have representative := successor entry member original (fun j => sign _ _) bound
  let next := appendProfile 1 entry original
  have included : suffixState A (by decide : 10 ≤ 11) ∈ represented ({next} : Set _) :=
    ⟨next, Set.mem_singleton next, appendPerm π, step⟩
  have transfer := terminal_represented ({next} : Set _) profiles.toList (by
    intro q member
    rw [Set.mem_singleton_iff.mp member]
    exact representative) _ included
  obtain ⟨weights, perm, mem, quantities⟩ := transfer
  refine ⟨weights, perm, mem, fun j => ?_⟩
  have cofactor := cofactors_eq_suffixState A shape (terminalColumn.symm (perm j))
  rw [Equiv.apply_symm_apply] at cofactor
  rw [cofactor]
  exact quantities j

#assert_trust kernel checkTerminalAt_sound
#assert_trust kernel checkIndexedTerminalParent_sound
#assert_trust kernel refute_of_indexed_replay

end NLA.AC12

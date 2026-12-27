import NLA.AC12.DenseTerminal

set_option autoImplicit false

namespace NLA.AC12

structure ReplayTables where
  table : ℕ → Array (Array ℤ)
  profiles : Array (List ℕ)
  profileIndex : Array ℕ

structure ReplayWitness extends ReplayTables where
  successors : (r : ℕ) → Array (Array (Option (SuccessorWitness (r + 1))))

def checkTerminalTable (cert : ReplayTables) : Bool :=
  (List.range (cert.table 10).size).all fun i =>
    checkTerminal cert.profiles (arrayValue ((cert.table 10)[i]?.getD #[])) (cert.profileIndex[i]?.getD 0)

def checkReplay (cert : ReplayWitness) : Bool :=
  ((cert.table 1)[0]? == some #[1, 1]) &&
    ((List.range 9).all fun i => checkLayer (i + 1) (11 - (i + 2)) 2029568
      (cert.table (i + 1)) (cert.table (i + 2)) (cert.successors (i + 1))) &&
    checkTerminalTable cert.toReplayTables && cert.profiles.toList.all (fun w => !checkProfile w 15856)

theorem refute_of_replayTables (cert : ReplayTables) (initial : ((cert.table 1)[0]? == some #[1, 1]) = true)
    (transitions : TransitionClosed (fun r => represented (arrayLayer r (cert.table r))) 2029568 10)
    (terminalChecked : checkTerminalTable cert = true)
    (profileTests : cert.profiles.toList.all (fun w => !checkProfile w 15856) = true) :
    ¬ OriginalConjecture := by
  let layer := fun r => arrayLayer r (cert.table r)
  refine refute_of_replay (fun r => represented (layer r)) ?_ transitions cert.profiles.toList profileTests
    (terminal_represented (layer 10) cert.profiles.toList ?_)
  · apply represented_of_mem
    have initialRow : (#[1, 1] : Array ℤ) ∈ cert.table 1 :=
      Array.mem_iff_getElem?.mpr ⟨0, eq_of_beq initial⟩
    refine ⟨_, initialRow, funext fun s => ?_⟩
    have values : ∀ i : Fin 2, arrayValue #[1, 1] i.val = 1 := by decide +kernel
    exact (values ⟨subsetMask s, subsetMask_lt s⟩).symm
  · rintro q ⟨entry, member, rfl⟩
    obtain ⟨i, found⟩ := Array.mem_iff_getElem?.mp member
    obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp found
    have checkedAt := List.all_eq_true.mp terminalChecked i (List.mem_range.mpr hi)
    rw [found] at checkedAt
    exact checkTerminal_sound _ _ _ checkedAt

/-- A successful check of the supplied replay data proves the exact
order-eleven counterexample. -/
theorem refute_of_checkedReplay (cert : ReplayWitness) (checked : checkReplay cert = true) :
    ¬ OriginalConjecture := by
  simp only [checkReplay, Bool.and_eq_true_iff] at checked
  obtain ⟨⟨⟨initial, transitions⟩, terminalChecked⟩, profileTests⟩ := checked
  let layer := fun r => arrayLayer r (cert.table r)
  refine refute_of_replayTables cert.toReplayTables initial (transitionClosed_represented layer _ _ ?_)
    terminalChecked profileTests
  intro r nonzero upper q member signs allowed keep
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := List.all_eq_true.mp transitions r (List.mem_range.mpr (by omega))
  exact checkLayer_sound _ _ _ _ _ _ h member signs allowed keep

#assert_trust kernel refute_of_checkedReplay

end NLA.AC12

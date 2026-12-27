import NLA.AC12.ExhaustiveReplay
import NLA.AC12.TreeCertificate
import NLA.AC12.DensePrefixTerms

set_option autoImplicit false

namespace NLA.AC12

structure TreeReplayWitness extends ReplayTables where
  trees : (r : ℕ) → Array (SignTree (ExtensionLeaf r))

/-- Cache the affine coefficients and weights once per parent. -/
def treeReplayBound (r m : ℕ) (q : ℕ → ℤ) : ℕ → ℕ → ℤ :=
  let terms := compileDensePrefixTerms r m q
  fun fixed row => evalDensePrefixTerms m terms fixed row

def checkTreeReplay (cert : TreeReplayWitness) : Bool :=
  ((cert.table 1)[0]? == some #[1, 1]) &&
    ((List.range 9).all fun i => checkTreeLayer (i + 1) (11 - (i + 2)) 2029568
      (cert.table (i + 1)) (cert.table (i + 2)) (treeReplayBound (i + 1) (11 - (i + 2)))
        (cert.trees (i + 1))) &&
    checkTerminalTable cert.toReplayTables && cert.profiles.toList.all (fun w => !checkProfile w 15856)

/-- Every accepted tree replay covers the actual normalized sign matrices
and proves the complete original negative answer. -/
theorem refute_of_checkedTreeReplay (cert : TreeReplayWitness) (checked : checkTreeReplay cert = true) :
    ¬ OriginalConjecture := by
  simp only [checkTreeReplay, Bool.and_eq_true_iff] at checked
  obtain ⟨⟨⟨initial, transitions⟩, terminalChecked⟩, profileTests⟩ := checked
  let layer := fun r => arrayLayer r (cert.table r)
  refine refute_of_replayTables cert.toReplayTables initial (transitionClosed_represented layer _ _ ?_)
    terminalChecked profileTests
  intro r nonzero upper q member signs allowed keep
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := List.all_eq_true.mp transitions r (List.mem_range.mpr (by omega))
  exact checkTreeLayer_sound _ _ _ _ _ _ (pruningBound_le_evalDensePrefixTerms _ _) _ h member signs allowed keep

#assert_trust kernel refute_of_checkedTreeReplay

end NLA.AC12

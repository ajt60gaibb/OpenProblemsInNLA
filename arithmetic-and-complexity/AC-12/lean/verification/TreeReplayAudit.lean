import NLA.AC12.TreeReplay

open NLA.AC12

private def firstInput : Array (Array ℤ) := #[#[1, 1]]
private def firstOutput : Array (Array ℤ) := #[#[2, 0, 0, -2], #[2, 0, 2, 0], #[2, 2, 2, 2]]
private def firstLayer : SignTree (ExtensionLeaf 1) :=
  .split 1 (.split 0 (.leaf (.finished (some ⟨2, []⟩))) (.leaf (.finished (some ⟨1, []⟩))))
    (.split 0 (.leaf (.finished (some ⟨1, [(0, 1)]⟩))) (.leaf (.finished (some ⟨0, []⟩))))

theorem checksFirstLayerInReverseBitOrder :
    checkTreeLayer 1 9 2029568 firstInput firstOutput (treeReplayBound 1 9) #[firstLayer] = true := by
  decide +kernel

theorem rejectsFinishedLeafWithUnknownBits :
    checkTreeLayer 1 9 2029568 firstInput firstOutput (treeReplayBound 1 9)
      #[.leaf (.finished (some ⟨2, []⟩))] = false := by
  decide +kernel

theorem prunesZeroProfileInOneLeaf :
    checkTreeLayer 1 9 2029568 #[#[0, 0]] #[] (treeReplayBound 1 9) #[.leaf .pruned] = true := by
  decide +kernel

#assert_trust kernel NLA.AC12.refute_of_checkedTreeReplay
#assert_trust kernel checksFirstLayerInReverseBitOrder
#assert_trust kernel rejectsFinishedLeafWithUnknownBits
#assert_trust kernel prunesZeroProfileInOneLeaf
#print axioms NLA.AC12.refute_of_checkedTreeReplay
#print axioms checksFirstLayerInReverseBitOrder
#print axioms rejectsFinishedLeafWithUnknownBits
#print axioms prunesZeroProfileInOneLeaf

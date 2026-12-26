import NLA.AC12.ReplayAffine

set_option autoImplicit false

namespace NLA.AC12

/-- A certificate can divide the remaining choices at any sign coordinate. -/
inductive SignTree (α : Type) : Type
  | leaf (data : α)
  | split (bit : ℕ) (positive negative : SignTree α)

def setRowBit (row bit : ℕ) (negative : Bool) : ℕ :=
  if negative then row ||| 2 ^ bit else row ^^^ (row &&& 2 ^ bit)

def SignTree.check {α : Type} (checkLeaf : ℕ → ℕ → α → Bool) (fixed row : ℕ) : SignTree α → Bool
  | .leaf data => checkLeaf fixed row data
  | .split bit positive negative =>
      let next := fixed ||| 2 ^ bit
      positive.check checkLeaf next (setRowBit row bit false) &&
      negative.check checkLeaf next (setRowBit row bit true)

theorem setRowBit_agrees (fixed row completed bit : ℕ) (same : row &&& fixed = completed &&& fixed) :
    setRowBit row bit (completed.testBit bit) &&& (fixed ||| 2 ^ bit) =
      completed &&& (fixed ||| 2 ^ bit) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hit : i = bit
  · subst i
    cases chosen : completed.testBit bit <;> cases previous : row.testBit bit <;>
      simp [setRowBit, chosen, previous]
  · have other : bit ≠ i := Ne.symm hit
    have previous := congrArg (·.testBit i) same
    simp only [Nat.testBit_and] at previous
    cases completed.testBit bit <;> simpa [setRowBit, Nat.testBit_two_pow_of_ne other] using previous

/-- A successful walk covers every completion of the initial mask. The leaf
checker can prune a cube or verify a full sign choice against a table. -/
theorem SignTree.check_sound {α : Type} (checkLeaf : ℕ → ℕ → α → Bool) (property : ℕ → Prop)
    (leafSound : ∀ fixed row data, checkLeaf fixed row data = true →
      ∀ completed, row &&& fixed = completed &&& fixed → property completed)
    (tree : SignTree α) (fixed row : ℕ) (accepted : tree.check checkLeaf fixed row = true)
    (completed : ℕ) (agreement : row &&& fixed = completed &&& fixed) : property completed := by
  induction tree generalizing fixed row with
  | leaf data => exact leafSound fixed row data accepted completed agreement
  | split bit positive negative positiveIH negativeIH =>
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp accepted
      have next := setRowBit_agrees fixed row completed bit agreement
      cases chosen : completed.testBit bit with
      | false => exact positiveIH _ _ left (chosen ▸ next)
      | true => exact negativeIH _ _ right (chosen ▸ next)

#assert_trust kernel SignTree.check_sound

end NLA.AC12

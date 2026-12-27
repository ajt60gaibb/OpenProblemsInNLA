import OAI.Optimization.LinearProgramming.RAM.Basic

/-! Address and register bounds for the pinned rational LP RAM. -/
namespace OAI.Optimization.LinearProgramming.RAM

/-- A common bound on the literal addresses loaded by the program. -/
def AddressConstantsBound (p : Program) (C : Nat) : Prop :=
  ∀ d n, Instr.addrConst d n ∈ p → n ≤ C

/-- Register access is indirect, but the only arithmetic generating new
addresses is unit increments and decrements. -/
theorem step_address_bound (p : Program) (s s' : State ℚ) (C : Nat)
    (constants : AddressConstantsBound p C) (bounded : ∀ a, s.index a ≤ C)
    (next : step p s = some s') : ∀ a, s'.index a ≤ C + 1 := by
  have widened (a : Nat) : s.index a ≤ C + 1 := (bounded a).trans (Nat.le_add_right _ _)
  unfold step at next
  split at next
  · rename_i instr _ hpc
    have member : instr ∈ p := List.mem_of_getElem? hpc
    cases instr <;> simp only [execInstr, Option.some.injEq] at next
    all_goals try { subst s'; exact widened }
    · split at next
      · contradiction
      · simp only [Option.some.injEq] at next
        subst s'
        exact widened
    · rename_i d n
      subst s'
      intro a
      by_cases hit : a = d
      · subst a
        simpa [State.putIndex] using (constants d n member).trans (Nat.le_add_right C 1)
      · simpa [State.putIndex, Function.update_of_ne hit] using widened a
    · rename_i d src
      subst s'
      intro a
      by_cases hit : a = d
      · subst a
        simpa [State.putIndex] using widened src
      · simpa [State.putIndex, Function.update_of_ne hit] using widened a
    · rename_i d src
      subst s'
      intro a
      by_cases hit : a = d
      · subst a
        simpa [State.putIndex] using Nat.add_le_add_right (bounded src) 1
      · simpa [State.putIndex, Function.update_of_ne hit] using widened a
    · rename_i d src
      subst s'
      intro a
      by_cases hit : a = d
      · subst a
        simpa [State.putIndex] using (Nat.sub_le (s.index src) 1).trans (widened src)
      · simpa [State.putIndex, Function.update_of_ne hit] using widened a
    · rename_i d src
      subst s'
      intro a
      by_cases hit : a = d
      · subst a
        simpa [State.putIndex] using widened (s.index src)
      · simpa [State.putIndex, Function.update_of_ne hit] using widened a
    · rename_i dst src
      subst s'
      intro a
      by_cases hit : a = s.index dst
      · subst a
        simpa [State.putIndex] using widened src
      · simpa [State.putIndex, Function.update_of_ne hit] using widened a
  · contradiction

theorem trace_address_bound (p : Program) (s : State ℚ) (k C : Nat)
    (t : Fin (k + 1) → State ℚ) (trace : Trace p s k t)
    (constants : AddressConstantsBound p C) (bounded : ∀ a, s.index a ≤ C)
    (i : Fin (k + 1)) : ∀ a, (t i).index a ≤ C + i.val := by
  obtain ⟨first, next⟩ := trace
  induction i using Fin.induction with
  | zero => simpa only [first, Fin.val_zero, Nat.add_zero] using bounded
  | succ i ih =>
      have guarded : AddressConstantsBound p (C + i.val) := fun d n h =>
        (constants d n h).trans (Nat.le_add_right _ _)
      simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_succ] using
        step_address_bound p _ _ (C + i.val) guarded ih (next i)

#print axioms trace_address_bound


def directDestination : Instr → Option Nat
  | .const d _ | .copy d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .div d _ _
  | .load d _ | .addrConst d _ | .addrCopy d _ | .incr d _ | .decr d _
  | .addrLoad d _ => some d
  | .store .. | .addrStore .. | .branchLT .. | .branchAddrLT .. | .jump .. | .halt .. => none

def DirectWritesBound (p : Program) (C : Nat) : Prop :=
  ∀ instr ∈ p, ∀ d, directDestination instr = some d → d ≤ C

def ZeroAbove (s : State ℚ) (C : Nat) : Prop :=
  ∀ a, C < a → s.data a = 0 ∧ s.index a = 0

private theorem data_write_preserves_zeroAbove (s : State ℚ) (C d : Nat) (q : ℚ)
    (hd : d ≤ C) (hz : ZeroAbove s C) : ZeroAbove (s.putData d q) C := by
  intro a ha
  have ne : a ≠ d := by omega
  simpa [State.putData, Function.update_of_ne ne] using hz a ha

private theorem addr_write_preserves_zeroAbove (s : State ℚ) (C d q : Nat)
    (hd : d ≤ C) (hz : ZeroAbove s C) : ZeroAbove (s.putIndex d q) C := by
  intro a ha
  have ne : a ≠ d := by omega
  simpa [State.putIndex, Function.update_of_ne ne] using hz a ha

theorem step_preserves_zeroAbove (p : Program) (s s' : State ℚ) (C : Nat)
    (writes : DirectWritesBound p C) (addresses : ∀ a, s.index a ≤ C)
    (zeros : ZeroAbove s C) (next : step p s = some s') : ZeroAbove s' C := by
  unfold step at next
  split at next
  · rename_i instr _ hpc
    have member : instr ∈ p := List.mem_of_getElem? hpc
    have writes' : ∀ d, directDestination instr = some d → d ≤ C := writes instr member
    cases instr <;> simp only [execInstr, Option.some.injEq] at next
    all_goals try { subst s'; exact zeros }
    all_goals try { subst s'; exact data_write_preserves_zeroAbove _ _ _ _ (writes' _ rfl) zeros }
    all_goals try { subst s'; exact addr_write_preserves_zeroAbove _ _ _ _ (writes' _ rfl) zeros }
    · split at next
      · contradiction
      · simp only [Option.some.injEq] at next
        subst s'
        exact data_write_preserves_zeroAbove _ _ _ _ (writes' _ rfl) zeros
    · subst s'
      exact data_write_preserves_zeroAbove _ _ _ _ (addresses _) zeros
    · subst s'
      exact addr_write_preserves_zeroAbove _ _ _ _ (addresses _) zeros
  · contradiction

theorem trace_memory_bound (p : Program) (s : State ℚ) (k C : Nat)
    (t : Fin (k + 1) → State ℚ) (trace : Trace p s k t)
    (writes : DirectWritesBound p (C + k)) (constants : AddressConstantsBound p C)
    (bounded : ∀ a, s.index a ≤ C) (zeros : ZeroAbove s (C + k)) (i : Fin (k + 1)) :
    ZeroAbove (t i) (C + k) := by
  have trace_copy := trace
  obtain ⟨first, next⟩ := trace
  induction i using Fin.induction with
  | zero => simpa only [first] using zeros
  | succ i ih =>
      have addr (a : Nat) : (t i.castSucc).index a ≤ C + k :=
        (trace_address_bound p s k C t trace_copy constants bounded i.castSucc a).trans
          (Nat.add_le_add_left (by omega) C)
      exact step_preserves_zeroAbove p _ _ _ writes addr ih (next i)

#print axioms trace_memory_bound

end OAI.Optimization.LinearProgramming.RAM

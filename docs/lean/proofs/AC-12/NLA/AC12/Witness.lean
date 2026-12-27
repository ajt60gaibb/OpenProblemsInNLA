import NLA.AC12.Ryser
import LeanCert.Tactic.Verification

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.AC12

/-- The negative entries are the diagonal and the four cyclic successor
positions in the leading 4 by 4 block. -/
def witness : Matrix (Fin 11) (Fin 11) ℤ :=
  fun i j => if i = j ∨ (i.val < 4 ∧ j.val = (i.val + 1) % 4) then -1 else 1

theorem witness_isSign : IsSign witness := by
  intro i j
  simp only [witness]
  split <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The exact value is computed by inclusion-exclusion over the 2048 row
subsets, with kernel evaluation of integer operations. -/
theorem witness_permanent : witness.permanent = 2029568 := by
  rw [permanent_eq_ryserValue]
  decide +kernel

#assert_trust kernel witness_isSign
#assert_trust kernel witness_permanent

end NLA.AC12

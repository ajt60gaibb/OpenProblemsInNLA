import NLA.AC12.IndexedTerminal

set_option autoImplicit false

namespace NLA.AC12

/-- Extract a signed coordinate without constructing a power of the radix. -/
def shiftedValue (entry mask : ℕ) : ℤ :=
  let digit := (entry >>> (24 * mask)) &&& 16777215
  if digit < 8388608 then (digit : ℤ) else (digit : ℤ) - 16777216

theorem shiftedValue_eq_packedValue (entry mask : ℕ) :
    shiftedValue entry mask = packedValue entry mask := by
  unfold shiftedValue packedValue
  rw [Nat.shiftRight_eq_div_pow]
  rw [show (16777215 : ℕ) = 2 ^ 24 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [pow_mul]
  rfl

#assert_trust kernel shiftedValue_eq_packedValue
#print axioms shiftedValue_eq_packedValue

end NLA.AC12

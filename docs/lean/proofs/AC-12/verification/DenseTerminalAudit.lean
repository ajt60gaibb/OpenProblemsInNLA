import NLA.AC12.ExhaustiveReplay

open NLA.AC12

private def cofactorExample (mask : Nat) : Int :=
  if mask = 1023 then 256 else if mask = 1022 then -384 else 128

private def expected : Array (List Nat) := #[[1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3]]

theorem acceptsSignedUnsortedCofactors : checkTerminal expected cofactorExample 0 = true := by
  decide +kernel

theorem rejectsInexactDivision :
    checkTerminal expected (fun mask => if mask = 1023 then 257 else cofactorExample mask) 0 = false := by
  decide +kernel

#assert_trust kernel NLA.AC12.refute_of_checkedReplay
#assert_trust kernel NLA.AC12.checkTerminal_sound
#assert_trust kernel acceptsSignedUnsortedCofactors
#assert_trust kernel rejectsInexactDivision
#print axioms NLA.AC12.refute_of_checkedReplay
#print axioms NLA.AC12.checkTerminal_sound
#print axioms acceptsSignedUnsortedCofactors
#print axioms rejectsInexactDivision

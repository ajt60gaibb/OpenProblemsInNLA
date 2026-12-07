import Proof

/-! Audits every declaration of `Proof.lean`; the build fails on a nonstandard axiom. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Proof | throwError "module Proof not found"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  for (name, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some idx then
      total := total + 1
      for ax in ← liftCoreM (collectAxioms name) do
        unless allowed.contains ax do
          throwError "{name} depends on nonstandard axiom {ax}"
  if total == 0 then throwError "no declarations found"
  logInfo m!"{total} declarations audited; only propext, Classical.choice, Quot.sound"

#print axioms MI09.MI09_dimension_two
#print axioms MI09.frobenius_dimension_two
#print axioms MI09.lower_bound_three

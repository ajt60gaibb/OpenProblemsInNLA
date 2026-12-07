import AlgebraicComplexity.Tensor.AsymptoticRank
import Mathlib.Basic.Complex.Basic

namespace AlgebraicComplexity.Examples

open Tensor
open scoped BigOperators

variable (K : Type*) [Field K]

private abbrev SmallSpace (K : Type*) := fun _ : Leg ↦ Fin 3 → K

/-- The three-vector tensor in the original AC-04 statement. -/
noncomputable def canonicalSmallCW : Tensor3 K (SmallSpace K) :=
  ∑ i : Fin 2,
    let a : Fin 3 → K := Pi.single 0 1
    let b : Fin 3 → K := Pi.single i.succ 1
    pure (K := K) (ofLegs a b b) + pure (K := K) (ofLegs b a b) +
      pure (K := K) (ofLegs b b a)

end AlgebraicComplexity.Examples

import Mathlib.LinearAlgebra.Matrix.Permanent

set_option autoImplicit false

namespace NLA.AC12

/-- A sign matrix has no entries other than -1 and +1. -/
def IsSign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, A i j = -1 ∨ A i j = 1

/-- The strict lower triangle consists of +1. The diagonal is unrestricted. -/
def PositiveBelowDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, j < i → A i j = 1

/-- The original all-orders permanent realization conjecture. -/
def OriginalConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℤ, IsSign A →
    ∃ B : Matrix (Fin n) (Fin n) ℤ,
      IsSign B ∧ PositiveBelowDiagonal B ∧ B.permanent = A.permanent

end NLA.AC12

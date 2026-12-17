import Mathlib

/-! The exact published counterexample format. -/

noncomputable section

namespace NLA.TR23

open scoped BigOperators Topology

abbrev Coefficients (A B C D : Type*) := (A × B × C × D) → ℂ

abbrev Coordinate := Fin 3 × Fin 3 × Fin 3 × Fin 2
abbrev Tensor := Coordinate → ℂ

/-- A decomposition into r arbitrary four-mode rank-one terms. Zero columns are allowed. -/
def HasRankLE {A B C D : Type*} (T : Coefficients A B C D) (r : ℕ) : Prop :=
  ∃ a : Fin r → A → ℂ, ∃ b : Fin r → B → ℂ, ∃ c : Fin r → C → ℂ,
    ∃ d : Fin r → D → ℂ,
      ∀ x, T x = ∑ j, a j x.1 * b j x.2.1 * c j x.2.2.1 * d j x.2.2.2

/-- Tensor rank in the four indicated modes. Target requires it to attain its least value. -/
def tensorRank {A B C D : Type*} (T : Coefficients A B C D) : ℕ :=
  sInf {r | HasRankLE T r}

/-- Every corresponding mode of a power is grouped using its entire word basis. -/
def power (T : Tensor) (N : ℕ) :
    Coefficients (Fin N → Fin 3) (Fin N → Fin 3) (Fin N → Fin 3) (Fin N → Fin 2) :=
  fun x => ∏ j : Fin N, T (x.1 j, x.2.1 j, x.2.2.1 j, x.2.2.2 j)

/-- The root sequence runs over exactly the positive tensor powers. -/
def rootSequence (T : Tensor) (m : ℕ) : ℝ :=
  (tensorRank (power T (m + 1)) : ℝ) ^ ((1 : ℝ) / (m + 1 : ℕ))

/-- This uses the actual root limit of the tensor, including for the zero tensor. -/
def sublevel (a : ℝ) : Set Tensor :=
  {T | ∃ r : ℝ, Filter.Tendsto (rootSequence T) Filter.atTop (nhds r) ∧ r ≤ a}

/-- A Zariski-closed set is the common zero locus of complex coordinate polynomials. -/
def ZariskiClosed (Z : Set Tensor) : Prop :=
  ∃ S : Set (MvPolynomial Coordinate ℂ), Z = {T | ∀ p ∈ S, MvPolynomial.eval T p = 0}

def cutoff : ℝ := (62 : ℝ) ^ (1 / 3 : ℝ)

/-- A witness to the failure of the original universal irreducibility assertion. -/
def Target : Prop :=
  (∀ T : Tensor, ∀ N : ℕ, 0 < N →
    IsLeast {r | HasRankLE (power T N) r} (tensorRank (power T N))) ∧
  (∀ T : Tensor, ∃ r : ℝ, Filter.Tendsto (rootSequence T) Filter.atTop (nhds r)) ∧
  ∃ X W : Set Tensor, ZariskiClosed X ∧ ZariskiClosed W ∧
    (sublevel cutoff ∩ X) ⊂ sublevel cutoff ∧
    (sublevel cutoff ∩ W) ⊂ sublevel cutoff ∧
    sublevel cutoff = (sublevel cutoff ∩ X) ∪ (sublevel cutoff ∩ W)

end NLA.TR23

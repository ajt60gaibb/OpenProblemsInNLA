import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Instances.Real.Lemmas

namespace NLA.NR02

open scoped BigOperators

/-- A finite halfspace presentation in an ambient real coordinate space. -/
structure Halfspaces (d rows : ℕ) where
  normal : Matrix (Fin rows) (Fin d) ℝ
  bound : Fin rows → ℝ

def Halfspaces.feasibleSet {d rows : ℕ} (P : Halfspaces d rows) : Set (Fin d → ℝ) :=
  {x | ∀ i, ∑ j, P.normal i j * x j ≤ P.bound i}

/-- Removing any one inequality strictly enlarges the feasible set. -/
def Halfspaces.IsIrredundant {d rows : ℕ} (P : Halfspaces d rows) : Prop :=
  ∀ i, ∃ x : Fin d → ℝ,
    (∀ j ≠ i, ∑ k, P.normal j k * x k ≤ P.bound j) ∧
    P.bound i < ∑ k, P.normal i k * x k

/-- For a compact full-dimensional feasible set, the irredundant rows describe all facets.
The vertex enumeration is bijective onto the set of extreme points. -/
def IsFullPresentation {d rows cols : ℕ} (P : Halfspaces d rows)
    (vertices : Fin cols → Fin d → ℝ) : Prop :=
  (interior P.feasibleSet).Nonempty ∧ IsCompact P.feasibleSet ∧ P.IsIrredundant ∧
    Function.Injective vertices ∧ Set.range vertices = P.feasibleSet.extremePoints ℝ

def slackMatrix {d rows cols : ℕ} (P : Halfspaces d rows)
    (vertices : Fin cols → Fin d → ℝ) : Matrix (Fin rows) (Fin cols) ℝ :=
  fun i c ↦ P.bound i - ∑ j, P.normal i j * vertices c j

def HasNonnegativeFactorization {ι κ : Type*} (X : Matrix ι κ ℝ) (r : ℕ) : Prop :=
  ∃ W : Matrix ι (Fin r) ℝ, ∃ H : Matrix (Fin r) κ ℝ,
    (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ H i j) ∧ X = W * H

noncomputable def nonnegativeRank {ι κ : Type*} (X : Matrix ι κ ℝ) : ℕ :=
  sInf {r | HasNonnegativeFactorization X r}

/-- The original column stack indexed by all pairs of column indices. -/
def stack {ι κ ι' κ' : Type*} (S : Matrix ι κ ℝ) (T : Matrix ι' κ' ℝ) :
    Matrix (ι ⊕ ι') (κ × κ') ℝ :=
  fun i c ↦ Sum.elim (fun a ↦ S a c.1) (fun b ↦ T b c.2) i

/-- A strict counterexample gives a negative answer to the original universal question. -/
def Target : Prop :=
  ∃ (d e m n p q : ℕ) (P : Halfspaces d m) (Q : Halfspaces e p)
    (V : Fin n → Fin d → ℝ) (U : Fin q → Fin e → ℝ),
      0 < d ∧ 0 < e ∧ IsFullPresentation P V ∧ IsFullPresentation Q U ∧
        nonnegativeRank (stack (slackMatrix P V) (slackMatrix Q U)) <
          nonnegativeRank (slackMatrix P V) + nonnegativeRank (slackMatrix Q U)

end NLA.NR02

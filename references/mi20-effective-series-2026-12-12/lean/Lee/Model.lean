import Lee.NeutralReverse
import Lee.NeutralRows
import Lee.Normalized

/-!
A finite positive matrix pair with specified nonzero spectra of its
difference, numerator and denominator. Zero eigenvalues are left free.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Block Lee.Neutral
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def spec (Q : Matrix ι ι ℂ) : Multiset ℝ := Q.charpoly.roots.map Complex.re
def pos (Q : Matrix ι ι ℂ) : Multiset ℝ := (spec Q).filter (0 < ·)
def neg (Q : Matrix ι ι ℂ) : Multiset ℝ := pos (-Q)

def mass (p : ℝ) (P : Multiset ℝ) : ℝ := (P.map fun a => a ^ p).sum
def Positive (P : Multiset ℝ) : Prop := ∀ x ∈ P, 0 < x

def expand (b : ℕ) (P : Multiset ℝ) : Multiset ℝ := b • (P.map fun x => x / (b:ℝ))
def prod (P R : Multiset ℝ) : Multiset ℝ := P.bind (fun x => R.map (fun y => x * y))

def Model (p : ℝ) (n : ℕ) (P N : Multiset ℝ) (u v : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ n) (X Y : Matrix (Fin k) (Fin k) ℂ),
    X.PosSemidef ∧ Y.PosSemidef ∧ pos (X-Y) = P ∧ neg (X-Y) = N ∧
    fidelityPower p X Y = u ∧ spectralSum (fun x => x ^ p) Y = v

def Matched (m : ℕ) (Q : Matrix ι ι ℂ) : Prop := expand (m-1) (pos Q) = neg Q

end Lee.Pair

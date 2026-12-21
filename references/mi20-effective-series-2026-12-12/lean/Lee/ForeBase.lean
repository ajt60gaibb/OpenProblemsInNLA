import Lee.TraceGradient
import Lee.Localize

set_option autoImplicit false
noncomputable section
namespace Lee.Fore
open Lee.Block Matrix NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}
def cost (p a : ℝ) (Q X Y : Mat n) : ℝ :=
  spectralSum (fun x => x ^ p) Y +
    a * (Matrix.trace ((X-Y-Q)ᴴ * (X-Y-Q))).re

def Optimal (p a : ℝ) (Q X Y : Mat n) : Prop :=
  ∀ R S : Mat n, R.PosSemidef → S.PosSemidef → (R*S).charpoly = (X*Y).charpoly →
    cost p a Q X Y ≤ cost p a Q R S

end Lee.Fore

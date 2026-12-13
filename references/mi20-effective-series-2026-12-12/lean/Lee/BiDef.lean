import Lee.PhaseDef

/-! Regularized determinant on the bidisk, and a scalar polynomial estimate. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Matrix Real
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

def pad (H : ℕ) : ℝ := 1 / (256 * (H:ℝ)^2)
def R (H : ℕ) : ℝ := 1 + 2 * pad H
def tmat {N : ℕ} (A B : Mat N) : Mat N := (-(1/4) : ℂ) • (A - Complex.I • B)
def bidet {N : ℕ} (H : ℕ) (T : Mat N) (x y : ℂ) : ℂ :=
  (((1:ℂ) + (rad H : ℂ)^2 * x*y) • (1 : Mat N) + ((rad H : ℂ)*x) • T +
    ((rad H : ℂ)*y) • Tᴴ).det

def ClosedBi (H : ℕ) := {z : ℂ × ℂ | ‖z.1‖ ≤ R H ∧ ‖z.2‖ ≤ R H}

/-- Uniform relative approximation on the distinguished boundary with a
specified degree in each variable and a normalized branch of the root. -/
def BidiskEstimate : Prop :=
  ∀ H : ℕ, 4 ≤ H → ∀ N : ℕ, 0 < N → ∀ J : Coeff N,
    J.IsHermitian → torus J 0 0 = 1 →
    (∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus J x y ≠ 0) →
    ∃ (f : ℂ × ℂ → ℂ) (G : Coeff (deg H)),
      ContinuousOn f (ClosedBi H) ∧ f (0,0) = 1 ∧
      (∀ z ∈ ClosedBi H, f z ^ N = torus J z.1 z.2 ^ (deg H - k H)) ∧
      G.IsHermitian ∧
      (∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖torus G x y - f (x,y)‖ < ‖f (x,y)‖)

end Lee.Phase

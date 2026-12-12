import Lee.RawPencil
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Angles, torus polynomials and the signs needed along complex circles. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Matrix Lee.Cert Real
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def k (H : ℕ) := (100*H)^4
def deg (H : ℕ) := H * k H
def rad (H : ℕ) : ℝ := 1 - 4 / (256 * (H:ℝ)^2)
def bracket (H : ℕ) (x θ : ℝ) : ℂ :=
  (((1 + rad H ^ 2) * Real.cos θ - rad H * x / 2 : ℝ) : ℂ) +
    (((1 - rad H ^ 2) * Real.sin θ : ℝ) : ℂ) * Complex.I
def beta (H : ℕ) (x θ : ℝ) := Complex.arg (bracket H x θ)
abbrev Coeff (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def q (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
def torus {n : ℕ} (G : Coeff n) (x y : ℂ) :=
  ∑ c, ∑ d, G c d * x ^ (c:ℕ) * y ^ (d:ℕ)
def circle {n : ℕ} (G : Coeff n) (a b θ : ℝ) : ℝ :=
  (q θ ^ n * torus G ((a + b * Complex.I) / q θ) ((a - b * Complex.I) / q θ)).re

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem herm {N : ℕ} {A B : Mat N} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (a b : ℝ) : (a • A + b • B).IsHermitian :=
  (ha.smul (star_trivial a)).add (hb.smul (star_trivial b))

def wave {N : ℕ} (H : ℕ) {M : Mat N} (hm : M.IsHermitian) (θ : ℝ) :=
  (k H:ℝ) * θ + (((deg H - k H : ℕ) : ℝ) / N) *
    ∑ i, beta H (hm.eigenvalues i) θ

def Alternates (n : ℕ) (f Φ : ℝ → ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0:ℝ) π, ∀ j : ℕ, j ≤ n → Φ θ = (j:ℝ)*π → 0 < (-1:ℝ)^j * f θ

def TorusSigns : Prop :=
  ∀ H : ℕ, 4 ≤ H → ∀ N : ℕ, 0 < N → ∀ A B : Mat N,
    ∀ (ha : A.IsHermitian) (hb : B.IsHermitian), ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
    ∃ G : Coeff (deg H), G.IsHermitian ∧
      ∀ a b : ℝ, a^2 + b^2 = 1 →
        Alternates (deg H) (circle G a b) (wave H (herm ha hb a b))

end Lee.Phase

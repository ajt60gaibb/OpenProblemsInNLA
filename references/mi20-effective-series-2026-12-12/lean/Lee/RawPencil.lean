import Lee.TailDef

/-! Simultaneous approximation in all directions of a two-variable pencil. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def Directional {n k : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (C D : Matrix (Fin k) (Fin k) ℂ) (u v e : ℝ) : Prop :=
  ∀ a b t : ℝ, tail (a • A + b • B) (t + (|a| * u + |b| * v)*e) / n ≤
    tail (a • C + b • D) t / k + 2*e

def PencilTheorem : Prop :=
  ∀ H : ℕ, 4 ≤ H → ∀ n : ℕ, 0 < n → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
    A.IsHermitian → B.IsHermitian → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
    ∃ (k : ℕ) (C D : Matrix (Fin k) (Fin k) ℂ),
      0 < k ∧ k ≤ 10^8 * H^5 ∧ C.IsHermitian ∧ D.IsHermitian ∧ ‖C‖ ≤ 4 ∧ ‖D‖ ≤ 4 ∧
      Directional A B C D 1 1 (1/H) ∧ Directional C D A B 1 1 (1/H)

def ScaledPencil : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1/2 → ∀ (x : Input) (d : ℝ), x.radius d → 0 < x.n →
    ∃ (k : ℕ) (C D : Matrix (Fin k) (Fin k) ℂ),
      0 < k ∧ k ≤ 2 * (10^6 * ⌈(1/s)^2⌉₊)^1000000 ∧ C.IsHermitian ∧ D.IsHermitian ∧
      ‖C‖ ≤ 4*d ∧ ‖D‖ ≤ 4*d^2 ∧
      Directional x.Q (x.Z*x.Z) C D d (d^2) (s^2) ∧ Directional C D x.Q (x.Z*x.Z) d (d^2) (s^2)

end Lee.Cert

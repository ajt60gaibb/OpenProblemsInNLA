/-
Copyright (c) 2026 Marcio Diaz (Space AI). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcio Diaz (Space AI)

Open Problem MI-20: Finite-matrix Hadamard Three-Lines interpolation bounds,
endpoint Schatten inequalities (`p = 1` and `p = 2`), and self-adjoint barrier.

Attribution: The finite-matrix complex-interpolation convexity in `1/p` and the
resulting bounds `((1 + √(min m n)) / 2)^(1 - 1/p)` and `((1 + √m) / 2)^(1 - 1/p)`
were proved earlier in the Evidence Press candidate manuscript *Sharp constants for
sums of matrix moduli when 1 < p < 2: The square case, an interpolation bound for
Lee's problem, and certified failure of rank-one extremisers* (Version 0.1.0-candidate,
15 November 2026, DOI 10.5281/zenodo.24237738, Theorem 2.3, Corollary 2.4, Section 7;
citing Lin–Zhang, Tang–Zhang, and Zhang for the `p = 2` endpoint constants).
-/
import NLA.MI20.Proof

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open Matrix Complex

namespace NLA.MI20

theorem matrixAbs_posSemidef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (matrixAbs A).PosSemidef :=
  Internal.matrixAbs_posSemidef A

theorem matrixAbs_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixAbs A * matrixAbs A = Aᴴ * A :=
  Internal.matrixAbs_mul_self A

theorem posSemidef_eq_of_sq_eq {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hsq : P * P = Q * Q) : P = Q :=
  Internal.posSemidef_eq_of_sq_eq hP hQ hsq

theorem schattenNorm_one_eq_trace_matrixAbs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 1 A = (Matrix.trace (matrixAbs A)).re :=
  Internal.schattenNorm_one_eq_trace_matrixAbs A

theorem schattenNorm_two_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (schattenNorm 2 A) ^ 2 = (Matrix.trace (Aᴴ * A)).re :=
  Internal.schattenNorm_two_sq A

theorem exists_unitary_mul_matrixAbs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, A = (U : Matrix (Fin n) (Fin n) ℂ) * matrixAbs A :=
  Internal.exists_unitary_mul_matrixAbs A

theorem norm_trace_mul_le_schattenHolder {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖Matrix.trace (X * Y)‖ ≤ schattenNorm q X * schattenNorm p Y :=
  Internal.norm_trace_mul_le_schattenHolder X Y hpq

theorem schattenNorm_one_sum_le {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 1 (∑ k : Fin m, A k) ≤ schattenNorm 1 (∑ k : Fin m, matrixAbs (A k)) :=
  Internal.schattenNorm_one_sum_le A

theorem schattenNorm_two_sum_le {n m : ℕ} (hm : 1 ≤ m) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (∑ k : Fin m, A k) ≤
      Real.sqrt ((1 + Real.sqrt (m : ℝ)) / 2) * schattenNorm 2 (∑ k : Fin m, matrixAbs (A k)) :=
  Internal.schattenNorm_two_sum_le hm A

theorem schattenNorm_two_sum_le_dim {n m : ℕ} (hn : 1 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (∑ k : Fin m, A k) ≤
      Real.sqrt ((1 + Real.sqrt (n : ℝ)) / 2) * schattenNorm 2 (∑ k : Fin m, matrixAbs (A k)) :=
  Internal.schattenNorm_two_sum_le_dim hn A

theorem schattenNorm_two_sum_le_min {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (∑ k : Fin m, A k) ≤
      Real.sqrt ((1 + Real.sqrt ((min m n : ℕ) : ℝ)) / 2) *
        schattenNorm 2 (∑ k : Fin m, matrixAbs (A k)) :=
  Internal.schattenNorm_two_sum_le_min hn hm A

theorem schattenNorm_hadamard_three_lines {n m : ℕ}
    {p₀ p p₁ θ C₀ C₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₀p : p₀ < p) (hpp₁ : p < p₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hinterp : 1 / p = (1 - θ) / p₀ + θ / p₁)
    (hC0_nonneg : 0 ≤ C₀) (hC1_nonneg : 0 ≤ C₁)
    (hC0 : ∀ B : Fin m → Matrix (Fin n) (Fin n) ℂ,
      schattenNorm p₀ (∑ k : Fin m, B k) ≤ C₀ * schattenNorm p₀ (∑ k : Fin m, matrixAbs (B k)))
    (hC1 : ∀ B : Fin m → Matrix (Fin n) (Fin n) ℂ,
      schattenNorm p₁ (∑ k : Fin m, B k) ≤ C₁ * schattenNorm p₁ (∑ k : Fin m, matrixAbs (B k)))
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (∑ k : Fin m, A k) ≤
      C₀ ^ (1 - θ) * C₁ ^ θ * schattenNorm p (∑ k : Fin m, matrixAbs (A k)) :=
  Internal.schattenNorm_hadamard_three_lines hp₀ hp₀p hpp₁ hθ0 hθ1 hinterp
    hC0_nonneg hC1_nonneg hC0 hC1 A

theorem mi20_hadamard_bound_min {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (∑ k : Fin m, A k) ≤
      ((1 + Real.sqrt ((min m n : ℕ) : ℝ)) / 2) ^ (1 - 1 / p) *
        schattenNorm p (∑ k : Fin m, matrixAbs (A k)) :=
  Internal.mi20_hadamard_bound_min hn hm hp1 hp2 A

theorem mi20_global_hadamard_bound {n m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (∑ k : Fin m, A k) ≤
      ((1 + Real.sqrt (m : ℝ)) / 2) ^ (1 - 1 / p) *
        schattenNorm p (∑ k : Fin m, matrixAbs (A k)) :=
  Internal.mi20_global_hadamard_bound hm hp1 hp2 A

theorem schattenNorm_sum_le_of_isHermitian {n m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ k : Fin m, (A k).IsHermitian) :
    schattenNorm p (∑ k : Fin m, A k) ≤
      schattenNorm p (∑ k : Fin m, matrixAbs (A k)) :=
  Internal.schattenNorm_sum_le_of_isHermitian hp A hA

end NLA.MI20

#print axioms NLA.MI20.matrixAbs_posSemidef
#print axioms NLA.MI20.matrixAbs_mul_self
#print axioms NLA.MI20.posSemidef_eq_of_sq_eq
#print axioms NLA.MI20.schattenNorm_one_eq_trace_matrixAbs
#print axioms NLA.MI20.schattenNorm_two_sq
#print axioms NLA.MI20.exists_unitary_mul_matrixAbs
#print axioms NLA.MI20.norm_trace_mul_le_schattenHolder
#print axioms NLA.MI20.schattenNorm_one_sum_le
#print axioms NLA.MI20.schattenNorm_two_sum_le
#print axioms NLA.MI20.schattenNorm_two_sum_le_dim
#print axioms NLA.MI20.schattenNorm_two_sum_le_min
#print axioms NLA.MI20.schattenNorm_hadamard_three_lines
#print axioms NLA.MI20.mi20_hadamard_bound_min
#print axioms NLA.MI20.mi20_global_hadamard_bound
#print axioms NLA.MI20.schattenNorm_sum_le_of_isHermitian

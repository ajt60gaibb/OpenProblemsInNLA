/-
Copyright (c) 2026 Marcio Diaz (Space AI). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcio Diaz (Space AI)

Open Problem MI-20: Finite-matrix Schatten p-norm definitions.
This file is the proof-independent statement boundary imported by both
`Challenge` and `NLA.MI20.Proof`. No local proof module is imported.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open Matrix Complex

noncomputable section

namespace NLA.MI20

/-- Spectral functional calculus for a Hermitian complex matrix `H`, applying
`f : ℝ → ℂ` to its eigenvalues in its orthonormal eigenbasis. -/
def spectralFun {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.diagonal (fun i => f (hH.eigenvalues i)) *
    star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

/-- Singular values of `A : Matrix (Fin n) (Fin n) ℂ`, defined as the square roots
of the eigenvalues of `Aᴴ * A`. -/
def singularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The matrix modulus `|A| := (Aᴴ * A)^{1/2}`. -/
def matrixAbs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  spectralFun (Matrix.isHermitian_conjTranspose_mul_self A) (fun x => (Real.sqrt x : ℂ))

/-- The Schatten `p`-norm `‖A‖_p = (∑ i, σ_i(A)^p)^(1/p)` for `p : ℝ`. -/
def schattenNorm {n : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (∑ i : Fin n, (singularValue A i) ^ p) ^ (1 / p)

end NLA.MI20

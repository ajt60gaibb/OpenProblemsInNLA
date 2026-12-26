import NLA.MI20.Definitions
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

set_option autoImplicit false

open NLA.MI20
open scoped Matrix

namespace Lee

/-- Continuity of a real function of the Gram matrix, with no restriction
on its rank or the multiplicities of its eigenvalues. -/
theorem continuous_spectralGram (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℂ =>
      spectralFun (Matrix.isHermitian_conjTranspose_mul_self A) (fun x => (f x : ℂ))) := by
  let G := fun A : Matrix (Fin n) (Fin n) ℂ => Aᴴ * A
  have heq : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      spectralFun (Matrix.isHermitian_conjTranspose_mul_self A) (fun x => (f x : ℂ)) =
        cfc f (G A) := by
    intro A
    dsimp only [G]
    rw [(Matrix.isHermitian_conjTranspose_mul_self A).cfc_eq]
    rfl
  simp_rw [heq]
  open Matrix.Norms.L2Operator in
    exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) f (a := G)
      (by simp) (by unfold G; fun_prop)
      (fun A => (Matrix.isHermitian_conjTranspose_mul_self A).isSelfAdjoint)
      hf.continuousOn

/-- The matrix modulus varies continuously, including on singular matrices. -/
theorem continuous_matrixAbs (n : ℕ) :
    Continuous (matrixAbs (n := n)) :=
  continuous_spectralGram n Real.continuous_sqrt

end Lee

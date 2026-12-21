import Lee.WtDefs

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Complex
open scoped ContDiff ComplexConjugate

def adj (ψ : X → ℝ) (t : ℝ) (i : Bool) (v : F) : F :=
  -(B i v) + (t : ℂ) • (B i (cplx ψ) * v)

def A (ψ : X → ℝ) (t : ℝ) (u : F) : F :=
  adj ψ t false (L false u) + adj ψ t true (L true u)

def prod (μ : Measure X) (ψ : X → ℝ) (t : ℝ) (u v : F) : ℝ :=
  ∫ z, Real.exp (-t * ψ z) * (u z * conj (v z)).re ∂μ

def Nice (n : ℕ) (u : F) := Smooth u ∧ Equiv n u

def DenseAt (μ : Measure X) (n : ℕ) (ψ : X → ℝ) (t : ℝ) : Prop :=
  ∀ u : F, Nice n u → ∀ ε : ℝ, 0 < ε →
    ∃ (v : F) (G : Coeff n), Nice n v ∧ Sq μ ψ t (u - (A ψ t v + homog G)) < ε

end Lee.Phase.Wt

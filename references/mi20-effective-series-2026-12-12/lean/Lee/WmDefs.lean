import Lee.WtDefs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Complex.Basic

/-! Radial projection from a real four-ball and two projective charts. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory

def ballWeight (z : V) : ℝ := ‖z.1‖^2 + ‖z.2‖^2
def ball : Set V := {z | ballWeight z ≤ 1}
def normalize (z : V) : V := (Real.sqrt (ballWeight z))⁻¹ • z
def μ₀ : Measure V := (volume ball)⁻¹ • (volume.restrict ball).map normalize
def spherePair : Measure X := μ₀.prod μ₀

def Preserves (f : V → V) : Prop :=
  (∃ L : V →ₗ[ℝ] V, (⇑L : V → V) = f) ∧ ∀ z, ballWeight (f z) = ballWeight z

def diag (a : ℂ) (z : V) : V := (z.1, a*z.2)
def center (a : ℂ) (z : V) : V :=
  ((z.1-z.2)/(Real.sqrt 2 : ℂ),a*(z.1+z.2)/(Real.sqrt 2 : ℂ))
def mob (a t : ℂ) : ℂ := a*(1+t)/(1-t)

end Lee.Phase.Wt

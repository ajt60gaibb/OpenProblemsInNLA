import Lee.BiDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Complex
open scoped ContDiff ComplexConjugate

abbrev V := ℂ × ℂ
abbrev X := V × V
abbrev F := X → ℂ

def U : Set X := {z | ‖z.1.1‖^2+‖z.1.2‖^2=1 ∧ ‖z.2.1‖^2+‖z.2.2‖^2=1}
def J (z : V) : V := (conj z.2,-conj z.1)
def T (i : Bool) (z : X) : X := if i then (0,J z.2) else (J z.1,0)
def turn (a : ℂ) (t : ℝ) (z : V) : V :=
  (Real.cos t : ℂ) • z + ((Real.sin t : ℂ) * a) • J z
def rot (i : Bool) (a : ℂ) (t : ℝ) (z : X) : X :=
  if i then (z.1, turn a t z.2) else (turn a t z.1,z.2)

def Invariant (μ : Measure X) : Prop :=
  ∀ (i : Bool) (a : ℂ), ‖a‖=1 → ∀ t : ℝ, MeasurePreserving (rot i a t) μ μ

def Smooth (f : F) : Prop := ∀ z ∈ U, ContDiffAt ℝ ∞ f z
def Equiv (n : ℕ) (f : F) : Prop :=
  ∀ (a b : ℂ), ‖a‖ = 1 → ‖b‖ = 1 → ∀ z ∈ U,
    f (a • z.1, b • z.2) = a^n * b^n * f z

def L (i : Bool) (f : F) : F := fun z =>
  (fderiv ℝ f z (T i z) + I * fderiv ℝ f z (I • T i z)) / 2
def B (i : Bool) (f : F) : F := fun z => conj (L i (fun x => conj (f x)) z)
def lap (v : F) : F := fun z => -B false (L false v) z - B true (L true v) z

def oneMon (a b c d : ℕ) (z : V) : ℂ :=
  z.1^a * z.2^b * (conj z.1^c * conj z.2^d)
def mon (a b c d e f g h : ℕ) : F := fun z =>
  oneMon a b c d z.1 * oneMon e f g h z.2
def homog {n : ℕ} (G : Coeff n) : F := fun z =>
  ∑ c, ∑ d, G c d * (z.1.1^(n-c.val) * z.1.2^c.val) * (z.2.1^(n-d.val) * z.2.2^d.val)

def cplx (ψ : X → ℝ) : F := fun z => (ψ z : ℂ)
def Curved (n : ℕ) (ψ : X → ℝ) : Prop :=
  ∀ z ∈ U, ∀ v : Bool → ℂ, 0 ≤
    (∑ i, ∑ j, (L j (B i (cplx ψ)) z + (if i=j then (n:ℂ) else 0)) * v i * conj (v j)).re

def Sq (μ : Measure X) (ψ : X → ℝ) (t : ℝ) (u : F) : ℝ :=
  ∫ z, Real.exp (-t * ψ z) * ‖u z‖^2 ∂μ
def Energy (μ : Measure X) (ψ : X → ℝ) (t : ℝ) (u : F) : ℝ :=
  Sq μ ψ t (L false u) + Sq μ ψ t (L true u)

def WeightedEstimate : Prop :=
  ∀ (μ : Measure X) [IsProbabilityMeasure μ], (∀ᵐ z ∂μ, z ∈ U) → Invariant μ →
  ∀ (n : ℕ) (ψ : X → ℝ) (u : F),
    (∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) → Equiv 0 (cplx ψ) → Curved n ψ →
    Smooth u → Equiv n u → ∀ ε : ℝ, 0 < ε → ∃ G : Coeff n,
      Sq μ ψ 1 (u - homog G) ≤ Energy μ ψ 1 u + ε

end Lee.Phase.Wt

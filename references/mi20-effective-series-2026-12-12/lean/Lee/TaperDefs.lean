import Lee.Model

/-! Spectral splitting and polynomial weights for finite amplification. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Taper
open Matrix Lee.Pair
open scoped Matrix ComplexOrder MatrixOrder
variable {n : ℕ}

def mix (P : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :=
  a • P + b • (1-P)
def cut (P : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :=
  mix P (Real.sqrt a) (Real.sqrt b)
def piece (P : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :=
  cut P a b * X * cut P a b

def scaleList (a : ℝ) (T : Multiset ℝ) : Multiset ℝ :=
  if a = 0 then 0 else T.map (fun x => a*x)

def bump (L i : ℕ) : ℝ := (i:ℝ) * ((L:ℝ)-i)
def weight (p : ℝ) (L i : ℕ) : ℝ := (bump L i) ^ (2/p)
def total (L : ℕ) : ℝ := ∑ i ∈ Finset.range L, bump L i ^ 2
def gain (L : ℕ) : ℝ := ∑ i ∈ Finset.range L, ((bump L (i+1) + bump L i)/2)^2

end Lee.Taper

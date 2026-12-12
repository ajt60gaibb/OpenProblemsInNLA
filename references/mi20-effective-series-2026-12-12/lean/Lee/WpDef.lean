import Lee.WtDefs

/-! Regularized logarithmic weight and elementary homogeneous inputs. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open scoped ContDiff ComplexConjugate

def edge (n : ℕ) (u : V) : ℝ := ‖u.1‖^(2*n) + ‖u.2‖^(2*n)
def edges (n : ℕ) (z : X) : ℝ := edge n z.1 * edge n z.2
def mass {N : ℕ} (G : Coeff N) (η : ℝ) (z : X) : ℝ :=
  ‖homog G z‖^2 + η * edges N z

def weight (H : ℕ) {N : ℕ} (G : Coeff N) (η : ℝ) (z : X) : ℝ :=
  (((deg H - k H : ℕ) : ℝ) / N) * Real.log (mass G η z) + Real.log (edges (k H) z)

def sumSq {ι : Type} [Fintype ι] (f : ι → F) (z : X) : ℝ := ∑ k, ‖f k z‖^2

structure Good (N : ℕ) (f : F) : Prop where
  smooth : ContDiff ℝ ∞ f
  bsmooth : ∀ i, ContDiff ℝ ∞ (B i f)
  lzero : ∀ i z, L i f z = 0
  lb : ∀ i j z, z ∈ U → L j (B i f) z = -(if i=j then (N:ℂ) else 0) * f z

end Lee.Phase.Wt

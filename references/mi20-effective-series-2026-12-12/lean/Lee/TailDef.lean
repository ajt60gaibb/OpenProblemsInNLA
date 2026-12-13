import Lee.Localize

/-! Spectral counts for an affine Hermitian pencil. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def tail {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  spectralSum (fun u => if t < u then 1 else 0) A

def Input.pencil (x : Input) (a b : ℝ) := a • x.Q + b • (x.Z * x.Z)

end Lee.Cert

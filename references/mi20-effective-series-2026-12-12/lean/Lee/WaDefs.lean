import Lee.WtDefs

/-! Affine coordinates and a common error scale on the two spheres. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt

def base (z : X) : ℂ := z.1.1 * z.2.1
def chart (z : X) : ℂ × ℂ := (z.1.2 / z.1.1, z.2.2 / z.2.1)
def liftFn (n : ℕ) (f : ℂ × ℂ → ℂ) (z : X) : ℂ := base z ^ n * f (chart z)
def patch (H : ℕ) (z : X) : Prop := base z ≠ 0 ∧ chart z ∈ ClosedBi H
def innerPatch (H : ℕ) (z : X) : Prop := base z ≠ 0 ∧
  ‖(chart z).1‖ ≤ 1 + pad H ∧ ‖(chart z).2‖ ≤ 1 + pad H

end Lee.Phase.Wt

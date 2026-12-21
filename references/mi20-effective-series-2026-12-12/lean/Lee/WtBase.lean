import Lee.WtDensity
import Lee.WtMon
import Lee.WtNorm

/-!
At zero weight, decompose every monomial of the given circle weights into
a Laplacian and a holomorphic polynomial. Linearity then gives the same
decomposition for the dense polynomial span.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory

theorem span_decomp {n : ℕ} {u : F}
    (hu : u ∈ Submodule.span ℂ {f : F | ∃ a b c d e k g h : ℕ,
      a+b = n+c+d ∧ e+k = n+g+h ∧ f = mon a b c d e k g h}) :
    Decomposes n u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,c,d,e,k,g,h,h₁,h₂,rfl⟩ := hx
    exact mon_decomp n a b c d e k g h h₁ h₂
  | zero => exact Decomposes.zero n
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul a _ _ hx => exact hx.smul a

/-- At the unweighted endpoint polynomial approximation and exact
decomposition suffice for density in the squared norm. -/
theorem dense_zero {μ : Measure X} [IsProbabilityMeasure μ] (hs : ∀ᵐ z ∂μ, z ∈ U)
    (n : ℕ) (ψ : X → ℝ) : DenseAt μ n ψ 0 := by
  intro u hu ε hε
  obtain ⟨p,hp,he⟩ := mon_dense hu.1.continuousOn hu.2
    (Real.sqrt_pos.mpr (half_pos hε))
  obtain ⟨v,G,hv,ev,hp⟩ := span_decomp hp
  refine ⟨v,G,⟨hv,ev⟩,?_⟩
  rw [A_at_zero]
  have h : ∀ x ∈ U, ‖(u - (lap v + homog G)) x‖ ≤ Real.sqrt (ε/2) := by
    intro x hx
    rw [Pi.sub_apply, ← hp hx]
    exact he x hx
  exact (sq_uniform hs ψ h).trans_lt ((Real.sq_sqrt (half_pos hε).le).trans_lt (half_lt_self hε))

end Lee.Phase.Wt

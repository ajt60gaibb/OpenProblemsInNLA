import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.LinearAlgebra.Trace

/-! Spectral support and the trace of an orthogonal projection. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Neutral
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_rank (P : Matrix ι ι ℂ) (_hp : P.IsHermitian) (h : P*P=P) :
    P.trace.re = (P.rank : ℝ) := by
  have he : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace]
  simp only [Complex.natCast_re]
  rfl

/-- The nonzero spectral projection of B. Matrices commuting with B preserve
its support even when B is singular. -/
theorem support (B : Matrix ι ι ℂ) (hb : B.PosSemidef) :
    ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P*P=P ∧ P*B=B ∧ P.rank ≤ B.rank ∧
      ∀ E : Matrix ι ι ℂ, E*B=B*E → E*P=P*E := by
  let f : ℝ → ℝ := fun x => x⁻¹ * x
  have hf : ContinuousOn f (spectrum ℝ B) := B.finite_real_spectrum.continuousOn _
  have hx : IsSelfAdjoint B := hb.isHermitian.isSelfAdjoint
  refine ⟨cfc f B, ?_, ?_, ?_, ?_, ?_⟩
  · exact cfc_predicate f B
  · rw [← cfc_mul f f B hf hf]
    apply cfc_congr
    intro x _
    by_cases h : x = 0 <;> simp [f,h]
  · have hh := cfc_mul f (fun x : ℝ => x) B hf continuousOn_id
    rw [cfc_id' ℝ B hx] at hh
    rw [← hh]
    exact (cfc_congr (g := fun x : ℝ => x) (by
      intro x _
      by_cases h : x = 0 <;> simp [f,h])).trans (cfc_id' ℝ B hx)
  · have hi : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ B) :=
      B.finite_real_spectrum.continuousOn _
    unfold f
    rw [cfc_mul (fun x : ℝ => x⁻¹) (fun x : ℝ => x) B hi continuousOn_id, cfc_id' ℝ B hx]
    exact rank_mul_le_right _ _
  · intro E he
    exact (hx.commute_cfc (show Commute B E from he.symm) f).symm.eq

end Lee.Neutral

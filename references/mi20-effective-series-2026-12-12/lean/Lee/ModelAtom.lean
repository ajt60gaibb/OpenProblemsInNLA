import Lee.Model

/-! Single eigenvalue and empty pairs for the balancing construction. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder

private def scalar (x : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.diagonal (fun _ => (x : ℂ))

private theorem scalar_psd {x : ℝ} (hx : 0 < x) : (scalar x).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨hx.le, rfl⟩

private theorem roots_scalar (x : ℝ) : (scalar x).charpoly.roots = {(x : ℂ)} := by
  simp [scalar, Matrix.charpoly_diagonal]

private theorem pos_scalar {x : ℝ} (hx : 0 < x) : pos (scalar x) = {x} := by
  simp [pos, spec, roots_scalar, hx]

private theorem neg_scalar {x : ℝ} (hx : 0 < x) : neg (scalar x) = 0 := by
  simp [neg, pos, spec, roots_charpoly_neg, roots_scalar, hx.le]

theorem atom_pos {x p : ℝ} (hp : 0 < p) (hx : 0 < x) : Model p 1 {x} 0 0 0 := by
  refine ⟨1, le_rfl, scalar x, 0, scalar_psd hx, PosSemidef.zero, ?_, ?_, ?_, ?_⟩
  · rw [sub_zero, pos_scalar hx]
  · rw [sub_zero, neg_scalar hx]
  · simp [fidelityPower, spectralSum, Matrix.charpoly_zero, Real.zero_rpow (half_pos hp).ne']
  · simp [spectralSum, Matrix.charpoly_zero, Real.zero_rpow hp.ne']

theorem atom_neg {x p : ℝ} (hp : 0 < p) (hx : 0 < x) : Model p 1 0 {x} 0 (x^p) := by
  refine ⟨1, le_rfl, 0, scalar x, PosSemidef.zero, scalar_psd hx, ?_, ?_, ?_, ?_⟩
  · rw [zero_sub]
    exact neg_scalar hx
  · rw [zero_sub, neg, neg_neg, pos_scalar hx]
  · simp [fidelityPower, spectralSum, Matrix.charpoly_zero, Real.zero_rpow (half_pos hp).ne']
  · simp [spectralSum, roots_scalar]

theorem atom_zero (p : ℝ) : Model p 0 0 0 0 0 := by
  refine ⟨0, le_rfl, 0, 0, PosSemidef.zero, PosSemidef.zero, ?_, ?_, ?_, ?_⟩ <;>
    simp [pos, neg, spec, fidelityPower, spectralSum]

end Lee.Pair

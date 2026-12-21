import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith

/-!
Extremal trace formulas on orthogonal projections for a shifted Hermitian
matrix. Diagonal weights in an eigenbasis always lie between zero and one.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix ComplexOrder

namespace Lee.Neutral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem trace_rotate (U : Matrix.unitaryGroup ι ℂ) (V : Matrix ι ι ℂ) :
    V.trace.re = ∑ i, ((star (U : Matrix ι ι ℂ) * V * U) i i).re := by
  have he : (star (U : Matrix ι ι ℂ) * V * U).trace = V.trace := by
    have hu : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.coe_mul_star_self U
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
  conv_lhs => rw [← he, Matrix.trace, Complex.re_sum]
  rfl

private theorem trace_spec (Q : Matrix ι ι ℂ) (hq : Q.IsHermitian) (V : Matrix ι ι ℂ) :
    (Q * V).trace.re = ∑ i, hq.eigenvalues i *
      ((star (hq.eigenvectorUnitary : Matrix ι ι ℂ) * V * hq.eigenvectorUnitary) i i).re := by
  let U := (hq.eigenvectorUnitary : Matrix ι ι ℂ)
  let D := diagonal (fun i => (hq.eigenvalues i : ℂ))
  have hs : Q = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hq.spectral_theorem
  have he : (Q * V).trace = (D * (star U * V * U)).trace := by
    rw [hs, Matrix.mul_assoc U D, Matrix.mul_assoc U, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.trace, Complex.re_sum]
  simp [D, Matrix.diagonal_mul, U]

private theorem diag_bound (U : Matrix.unitaryGroup ι ℂ) (V : Matrix ι ι ℂ)
    (hv : V.IsHermitian) (hv2 : V * V = V) (i : ι) :
    let v := ((star (U : Matrix ι ι ℂ) * V * U) i i).re
    0 ≤ v ∧ v ≤ 1 := by
  have h₀ : V.PosSemidef := by
    simpa only [hv.eq, hv2] using posSemidef_conjTranspose_mul_self V
  have h₁ : (1 - V).PosSemidef := by
    have hh := posSemidef_conjTranspose_mul_self (1 - V)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hv.eq, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hv2, sub_self, sub_zero] at hh
    exact hh
  have hlo := (Complex.nonneg_iff.mp
    ((h₀.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)).diag_nonneg (i := i))).1
  have hhi := (Complex.nonneg_iff.mp
    ((h₁.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)).diag_nonneg (i := i))).1
  refine ⟨hlo, ?_⟩
  rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Unitary.coe_star_mul_self, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re,
    Complex.one_re] at hhi
  exact sub_nonneg.mp hhi

/-- A maximizing orthogonal projection keeps the eigenvalues strictly above t. -/
theorem proj_max (Q : Matrix ι ι ℂ) (hq : Q.IsHermitian) (t : ℝ) :
    ∃ V : Matrix ι ι ℂ, V.IsHermitian ∧ V*V=V ∧
      (Q*V).trace.re - t * V.trace.re = ∑ i, max (hq.eigenvalues i - t) 0 := by
  let U := (hq.eigenvectorUnitary : Matrix ι ι ℂ)
  let f : ι → ℂ := fun i => if t < hq.eigenvalues i then 1 else 0
  let D := diagonal f
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hq.eigenvectorUnitary
  have hD : D * D = D := by
    rw [show D = diagonal f from rfl, diagonal_mul_diagonal]
    congr 1
    funext i
    unfold f
    split <;> simp
  let V := U * D * star U
  have hd : star U * V * U = D := by
    rw [show V = _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
  refine ⟨V, ?_, ?_, ?_⟩
  · have hh : D.IsHermitian := by
      rw [Matrix.IsHermitian, show D = diagonal f from rfl, diagonal_conjTranspose]
      congr 1
      funext i
      unfold f
      simp
    unfold V
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc]
  · change V * (U * D * star U) = V
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hv : V * U = U * D := by
      rw [show V = _ from rfl, Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [hv, Matrix.mul_assoc U D D, hD]
  · rw [trace_spec Q hq V, trace_rotate hq.eigenvectorUnitary V, hd,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t < hq.eigenvalues i
    · simp [D, f, h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [D, f, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- Every orthogonal projection gives a lower bound for the positive trace of -Q-tI. -/
theorem proj_le (Q : Matrix ι ι ℂ) (hq : Q.IsHermitian) (t : ℝ)
    (V : Matrix ι ι ℂ) (hv : V.IsHermitian) (hv2 : V*V=V) :
    -(Q*V).trace.re - t * V.trace.re ≤ ∑ i, max (-hq.eigenvalues i - t) 0 := by
  rw [trace_spec Q hq V, trace_rotate hq.eigenvectorUnitary V,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h₀,h₁⟩ := diag_bound hq.eigenvectorUnitary V hv hv2 i
  rw [← neg_mul, ← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) h₀).trans
    (mul_le_of_le_one_right (le_max_right _ _) h₁)

end Lee.Neutral

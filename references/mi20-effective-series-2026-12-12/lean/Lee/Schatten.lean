import Lee.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Spectral sums for finite-dimensional complex matrices.
Continuity does not require continuous choices of eigenvalue labels or eigenvectors.
-/

set_option autoImplicit false

open Matrix NLA.MI20

namespace Lee

private lemma real_trace_spectralFun {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (f : ℝ → ℂ) :
    (Matrix.trace (spectralFun hH f)).re =
      ∑ i : Fin n, (f (hH.eigenvalues i)).re := by
  unfold spectralFun
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal,
    Complex.re_sum]

/-- The sum of a continuous real-valued function of the singular values
is continuous in the matrix entries. -/
theorem continuous_singularValue_sum (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℂ =>
      ∑ i : Fin n, f (singularValue A i)) := by
  have h := Complex.continuous_re.comp
    (continuous_spectralGram n (hf.comp Real.continuous_sqrt)).matrix_trace
  simpa only [Function.comp_def, real_trace_spectralFun,
    Complex.ofReal_re, singularValue] using h

/-- Continuity of the Schatten functional, also in the range below one. -/
theorem continuous_schattenNorm (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Continuous (schattenNorm (n := n) p) := by
  exact (continuous_singularValue_sum n (Real.continuous_rpow_const hp.le)).rpow_const
    (fun _ => Or.inr (one_div_nonneg.mpr hp.le))

end Lee

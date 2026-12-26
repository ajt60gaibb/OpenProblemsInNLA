import Lee.HVAffine
import Lee.HVCompanion
import Lee.HVGram
import Lee.HVReflect
import Lee.HVSimilarity

/-!
A Hermitian pencil for a monic polynomial with simple real roots in
every finite direction, all growing at most linearly. This is the
special determinantal representation needed by the pencil argument.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.HV
open Matrix Polynomial
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Turn any polynomial matrix symmetrizable by a positive polynomial
metric on the real axis into a polynomial Hermitian matrix of the same
size with the same characteristic polynomial at every real parameter. -/
theorem polynomial_realization {n : ℕ} (hn : 0 < n)
    (J M : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (hm : ∀ t : ℝ, (ev t M).PosDef)
    (hj : ∀ t : ℝ, ev t M * ev t J = (ev t J)ᴴ * ev t M) :
    ∃ K : Matrix (Fin n) (Fin n) (Polynomial ℂ), ∀ t : ℝ,
      (ev t K).IsHermitian ∧ (ev t K).charpoly = (ev t J).charpoly := by
  obtain ⟨S₀,g,hg₀⟩ := gram scalarFactor M hm
  obtain ⟨S,hg,hs⟩ := stable_factor hn hm hg₀
  have hu (t : ℝ) : S.det.eval (t:ℂ) ≠ 0 := hs _ (by simp)
  have he (t : ℝ) := reflect_eq (hu t) (hg t).2 (hj t)
  obtain ⟨K,hk⟩ := reflect_dvd hs he
  refine ⟨K, fun t => ?_⟩
  have hd : (ev t S).det ≠ 0 := by rw [ev_det]; exact hu t
  rw [eval_quotient (hu t) hk]
  refine ⟨conjugate_hermitian hd (hg t).2 (hj t), ?_⟩
  rw [Matrix.charpoly_mul_comm,
    Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]

end Lee.HV

namespace Lee.Cert
open Lee.HV Matrix Polynomial
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Hermitian determinantal representation, in the affine chart of
the strictly hyperbolic ternary polynomial. -/
theorem hermitianRepresentation : HermitianRepresentation := by
  intro n hn P hm hd hr
  obtain ⟨J,M,hJ⟩ := companion hn hm hd hr
  obtain ⟨K,hK⟩ := polynomial_realization hn J M
    (fun t => (hJ t).2.1) (fun t => (hJ t).2.2)
  have hh (t : ℝ) : (ev t K).charpoly = P.map (Polynomial.evalRingHom (t : ℂ)) :=
    (hK t).2.trans (hJ t).1
  obtain ⟨A,B,hA,hB,he⟩ := affine K (fun t => (hK t).1) (by
    intro t
    rw [hh t]
    exact hr t)
  refine ⟨A,B,hA,hB,fun t => ?_⟩
  rw [he t, hh t]

end Lee.Cert

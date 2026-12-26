import Lee.HVScalar

/-!
A Hermitian rational matrix with one common polynomial denominator
that has no roots in the closed upper half-plane is polynomial. The
identity on the real axis extends polynomially, then coprimality with
the reflected denominator cancels every factor simultaneously.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.HV
open Matrix Polynomial
open scoped Matrix ComplexOrder ComplexConjugate

private theorem reflect_eval (p : Polynomial ℂ) (t : ℝ) :
    (p.map (starRingEnd ℂ)).eval (t:ℂ) = star (p.eval (t:ℂ)) := by
  have he := Polynomial.eval_map_apply (p:=p) (starRingEnd ℂ) (t:ℂ)
  rw [Complex.conj_ofReal] at he
  exact he

theorem reflect_dvd {n : ℕ} {S : Matrix (Fin n) (Fin n) (Polynomial ℂ)}
    {p : Polynomial ℂ} (h : ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0)
    (he : ∀ t : ℝ, star (p.eval (t:ℂ)) • ev t S = p.eval (t:ℂ) • (ev t S)ᴴ) :
    ∃ T : Matrix (Fin n) (Fin n) (Polynomial ℂ), S = p • T := by
  have hd (i j : Fin n) : p ∣ S i j := by
    apply (stable_coprime h).dvd_of_dvd_mul_left
    refine ⟨(S j i).map (starRingEnd ℂ), poly_ext ?_⟩
    intro t
    rw [eval_mul, eval_mul, reflect_eval, reflect_eval]
    have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) (he t)
    simpa only [Matrix.smul_apply, smul_eq_mul, conjTranspose_apply, ev_apply] using hij
  choose T hT using hd
  refine ⟨Matrix.of T, ?_⟩
  apply Matrix.ext
  intro i j
  exact hT i j

end Lee.HV

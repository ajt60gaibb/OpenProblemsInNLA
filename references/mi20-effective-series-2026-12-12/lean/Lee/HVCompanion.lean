import Lee.HVDefs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
For a monic polynomial depending polynomially on a parameter, take the
companion matrix in the power basis and the Hankel matrix of traces of
its powers. At every real parameter with simple real roots the Hankel
matrix is the Gram matrix of an invertible Vandermonde matrix. This
gives a polynomial positive symmetrizer without selecting any continuous
labelling of the roots.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.HV
open Matrix Polynomial
open scoped Matrix ComplexOrder

variable {n : ℕ}

private def powerComp (n : ℕ) {R : Type} [CommRing R] (P : Polynomial R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if h : j.val + 1 < n then
    (if i = ⟨j.val + 1,h⟩ then 1 else 0) else -P.coeff i.val

private theorem powerComp_root {P : Polynomial ℂ} (hm : P.Monic) (hd : P.natDegree = n)
    {z : ℂ} (hz : P.eval z = 0) :
    (∑ i : Fin n, z ^ i.val * (-P.coeff i.val)) = z ^ n := by
  have hc : P.coeff n = 1 := hd ▸ hm.coeff_natDegree
  rw [eval_eq_sum_range, hd, Finset.sum_range_succ, hc, one_mul,
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i * z ^ i)] at hz
  simp only [mul_neg, Finset.sum_neg_distrib]
  rw [← neg_eq_iff_add_eq_zero.mpr hz]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem powerComp_mul {P : Polynomial ℂ} (hm : P.Monic) (hd : P.natDegree = n)
    (r : Fin n → ℂ) (hr : ∀ i, P.eval (r i) = 0) :
    SemiconjBy (vandermonde r) (powerComp n P) (diagonal r) := by
  unfold SemiconjBy
  ext i j
  rw [Matrix.mul_apply, diagonal_mul, vandermonde_apply]
  by_cases hj : j.val + 1 < n
  · simp [powerComp, hj, vandermonde_apply, mul_ite, pow_succ, mul_comm]
  · have he : n = j.val + 1 := by omega
    simp only [powerComp, of_apply, dite_eq_right hj, vandermonde_apply]
    rw [powerComp_root hm hd (hr i), congrArg (fun k : ℕ => r i ^ k) he, pow_succ, mul_comm]

private theorem companion_char {J V : Matrix (Fin n) (Fin n) ℂ}
    {r : Fin n → ℂ} (hv : IsUnit V.det) (h : SemiconjBy V J (diagonal r)) :
    J.charpoly = ∏ i, (X - C (r i)) := by
  rw [← charpoly_diagonal]
  calc
    _ = (V⁻¹ * (V * J)).charpoly := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hv, one_mul]
    _ = _ := by
      rw [h.eq, charpoly_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hv, mul_one]

private theorem companion_trace {J V : Matrix (Fin n) (Fin n) ℂ}
    {r : Fin n → ℂ} (hv : IsUnit V.det) (h : SemiconjBy V J (diagonal r)) (k : ℕ) :
    (J ^ k).trace = ∑ i, r i ^ k := by
  calc
    _ = (V⁻¹ * (V * J ^ k)).trace := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hv, one_mul]
    _ = _ := by
      rw [(h.pow_right k).eq, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hv,
        mul_one, diagonal_pow, trace_diagonal]
      rfl

private theorem companion_gram {r : Fin n → ℂ} (hr : ∀ i, star (r i) = r i)
    (i j : Fin n) :
    ((vandermonde r)ᴴ * vandermonde r) i j = ∑ k, r k ^ (i.val+j.val) := by
  have hv : (vandermonde r)ᴴ = (vandermonde r)ᵀ := by
    ext a b
    rw [conjTranspose_apply, transpose_apply, vandermonde_apply, star_pow, hr]
  rw [hv, vandermonde_transpose_mul_vandermonde]

private theorem companion_symm {J V : Matrix (Fin n) (Fin n) ℂ}
    {r : Fin n → ℂ} (hr : ∀ i, star (r i) = r i) (h : SemiconjBy V J (diagonal r)) :
    (Vᴴ * V) * J = Jᴴ * (Vᴴ * V) := by
  have hd : (diagonal r)ᴴ = diagonal r := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [conjTranspose_apply, diagonal_apply_eq, hr]
    · rw [conjTranspose_apply, diagonal_apply_ne _ (Ne.symm h), diagonal_apply_ne _ h, star_zero]
  have hv := congrArg Matrix.conjTranspose h.eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hd] at hv
  rw [Matrix.mul_assoc, h.eq, ← Matrix.mul_assoc Jᴴ, hv, Matrix.mul_assoc]

private theorem companion_map (z : ℂ) (P : Polynomial (Polynomial ℂ)) :
    ev z (powerComp n P) = powerComp n (P.map (evalRingHom z)) := by
  ext i j
  rw [ev_apply, powerComp, powerComp, of_apply, of_apply]
  split
  · split <;> simp
  rw [eval_neg, coeff_map]
  rfl

private def companionMoment (J : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  Matrix.of fun i j => (J ^ (i.val+j.val)).trace

private theorem companion_moment_eval (z : ℂ)
    (J : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (i j : Fin n) :
    ev z (companionMoment J) i j = ((ev z J) ^ (i.val+j.val)).trace := by
  rw [ev_apply, companionMoment, of_apply, ← map_pow, Matrix.trace, Matrix.trace, eval_finsetSum]
  rfl

/-- A polynomial companion and positive polynomial symmetrizer for a
monic family with distinct real roots on each real slice. -/
theorem companion {n : ℕ} (_hn : 0 < n) {P : Polynomial (Polynomial ℂ)}
    (hm : P.Monic) (hd : P.natDegree = n)
    (hr : ∀ t : ℝ, ∃ r : Fin n → ℝ, Function.Injective r ∧
      (∀ i, |r i| ≤ 4 * Real.sqrt (1 + t^2)) ∧
      P.map (Polynomial.evalRingHom (t : ℂ)) = ∏ i, (Polynomial.X - Polynomial.C (r i : ℂ))) :
    ∃ J M : Matrix (Fin n) (Fin n) (Polynomial ℂ), ∀ t : ℝ,
      (ev t J).charpoly = P.map (Polynomial.evalRingHom (t : ℂ)) ∧
      (ev t M).PosDef ∧ ev t M * ev t J = (ev t J)ᴴ * ev t M := by
  let J := powerComp n P
  refine ⟨J, companionMoment J, ?_⟩
  intro t
  obtain ⟨r, hr, _, hP⟩ := hr t
  let a := fun i => (r i : ℂ)
  let V := vandermonde a
  let f := evalRingHom (t:ℂ)
  have he (i) : star (a i) = a i := by simp [a]
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr (Complex.ofReal_injective.comp hr))
  have hz (i) : (P.map f).eval (a i) = 0 := by
    rw [show P.map f = _ from hP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a])
  have hs : SemiconjBy V (ev t J) (diagonal a) := by
    unfold J
    rw [companion_map]
    exact powerComp_mul (hm.map f) ((hm.natDegree_map f).trans hd) a hz
  have hg : ev t (companionMoment J) = Vᴴ * V := by
    ext i j
    rw [companion_moment_eval, companion_trace hv hs]
    exact (companion_gram he i j).symm
  rw [hg]
  refine ⟨(companion_char hv hs).trans hP.symm, ?_, companion_symm he hs⟩
  have hi := mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det V).mpr hv)
  simpa only [Matrix.mul_one] using PosDef.one.conjTranspose_mul_mul_same hi

end Lee.HV

import Lee.HVDefs
import Mathlib.Analysis.Polynomial.Basic

/-! A Hermitian polynomial pencil with linearly bounded real roots is affine. -/

set_option autoImplicit false
noncomputable section

open Matrix Polynomial Filter Bornology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Lee.HV

private theorem linear_growth {P : Polynomial ℂ}
    (h : ∀ t : ℝ, ‖P.eval (t:ℂ)‖ ≤ 4 * Real.sqrt (1 + t^2)) :
    P.degree ≤ 1 := by
  by_contra! hdeg
  have hd : (X : Polynomial ℂ).degree < P.degree := by rw [degree_X]; exact hdeg
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) atTop (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards with t
    simpa [Real.norm_eq_abs] using le_abs_self t
  have he := ((Polynomial.isLittleO_cobounded_of_degree_lt hd).comp_tendsto ht).bound
    (show (0:ℝ) < 1 / 16 by norm_num)
  obtain ⟨t, ht', h₁⟩ := (he.and (eventually_ge_atTop (1:ℝ))).exists
  have h₂ : t ≤ 1/16 * ‖P.eval (t:ℂ)‖ := by
    simpa [Function.comp, Real.norm_eq_abs, abs_of_pos (show 0 < t by linarith)] using ht'
  have h₃ : Real.sqrt (1 + t^2) ≤ 2*t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith⟩
  linarith [h t]

variable {n : ℕ}

private theorem entry_le_op (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ (Fin n) := PiLp.single 2 j 1
  have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec x)
  simpa [x, PiLp.norm_single, Matrix.mulVec_single] using h

/-- An eigenvalue bound read directly from the factored characteristic polynomial. -/
theorem norm_of_charpoly {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.IsHermitian) {d : ℝ}
    (hd : 0 ≤ d) {r : Fin n → ℝ} (hb : ∀ i, |r i| ≤ d)
    (hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i : ℂ))) :
    ‖A‖ ≤ d := by
  have he {t : ℝ} (ht : t ∈ spectrum ℝ A) : |t| ≤ d := by
    have hm : (t:ℂ) ∈ spectrum ℂ A := by
      rw [ha.spectrum_eq_image_range]
      rw [ha.spectrum_real_eq_range_eigenvalues] at ht
      exact ⟨t,ht,rfl⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, Polynomial.IsRoot.def,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hm
    obtain ⟨i,_,hi⟩ := hm
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [Complex.ofReal_injective hi]
    exact hb i
  rcases subsingleton_or_nontrivial (Matrix (Fin n) (Fin n) ℂ) with h|h
  · simpa [Subsingleton.elim A 0] using hd
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum A ha.isSelfAdjoint with ht|ht
  · simpa using he ht
  · simpa using he ht

theorem affine (J : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (hj : ∀ t : ℝ, (ev t J).IsHermitian)
    (hr : ∀ t : ℝ, ∃ r : Fin n → ℝ, Function.Injective r ∧
      (∀ i, |r i| ≤ 4 * Real.sqrt (1 + t^2)) ∧
      (ev t J).charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i : ℂ))) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      ∀ t : ℝ, t • A + B = ev t J := by
  refine ⟨_,_, (hj 1).sub (hj 0), hj 0, ?_⟩
  intro t
  ext i j
  have hd : (J i j).degree ≤ 1 := by
    apply linear_growth
    intro x
    obtain ⟨r,_,hb,hc⟩ := hr x
    exact (entry_le_op (ev x J) i j).trans (norm_of_charpoly (hj x) (by positivity) hb hc)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, ev_apply,
    Complex.real_smul, Complex.ofReal_zero, Complex.ofReal_one]
  rw [Polynomial.eq_X_add_C_of_degree_le_one hd]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  ring

end Lee.HV

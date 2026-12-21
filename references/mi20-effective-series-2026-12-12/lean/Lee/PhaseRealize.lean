import Lee.PhaseRoots
import Lee.HVAffine

/-! Read the operator norm and strict spectral counts of an affine
realization in either orientation of a unit direction. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Matrix Lee.Cert Lee.Block Real
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

private theorem descaled_zero (M : Mat n) {L x : ℝ} (hL : L ≠ 0)
    (hz : (L • M).charpoly.eval ((L*x : ℝ) : ℂ) = 0) :
    M.charpoly.eval (x:ℂ) = 0 := by
  have he : L • M = (L : ℂ) • M := by
    ext i j
    simp [Complex.real_smul]
  rw [he, Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Complex.ofReal_mul, mul_smul, ← smul_sub, Matrix.det_smul] at hz
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL))

/-- The factorization uses distinct real roots and remains valid when
the scale factor is negative. -/
theorem realize {C D : Mat n} (hc : C.IsHermitian) (hd : D.IsHermitian)
    {a b L t : ℝ} (ha : L*a=t) (hb : L*b=1) {w : Fin n → ℝ}
    (hi : Function.Injective w) (hw : ∀ i, w i ∈ Set.Ioo 0 π)
    (hz : ∀ i, (t • C + D).charpoly.eval ((4*L*Real.cos (w i) : ℝ) : ℂ) = 0) :
    ‖a • C + b • D‖ ≤ 4 ∧
      ∀ θ ∈ Set.Icc (0:ℝ) π, tail (a • C + b • D) (4*Real.cos θ) =
        ∑ i, if w i < θ then (1:ℝ) else 0 := by
  let M := a • C + b • D
  let r := fun i => 4 * Real.cos (w i)
  have he : L • M = t • C + D := by
    unfold M
    rw [smul_add, smul_smul, smul_smul, ha, hb, one_smul]
  have hL : L ≠ 0 := left_ne_zero_of_mul (hb ▸ one_ne_zero : L*b ≠ 0)
  have hw' (i : Fin n) : w i ∈ Set.Icc 0 π := Set.Ioo_subset_Icc_self (hw i)
  have hr : Function.Injective r := by
    intro i j hij
    apply hi
    apply Real.strictAntiOn_cos.injOn (hw' i) (hw' j)
    exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) hij
  have hdeg : M.charpoly.natDegree ≤ n := by simp
  have hz' (i : Fin n) : M.charpoly.eval (r i : ℂ) = 0 := by
    apply descaled_zero M hL
    rw [he, show L * r i = 4*L*Real.cos (w i) by unfold r; ring]
    exact hz i
  have hp := product_full (Matrix.charpoly_monic M) hdeg hr hz'
  have hr' (i : Fin n) : |r i| ≤ 4 := by
    unfold r
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (mul_one _)
  refine ⟨Lee.HV.norm_of_charpoly (herm hc hd a b) (by norm_num) hr' hp, ?_⟩
  intro θ hθ
  change tail M _ = _
  rw [tail, spectralSum, hp, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      Function.comp_def, Complex.ofReal_re]
    change (∑ i, if 4 * Real.cos θ < r i then (1:ℝ) else 0) = _
    apply Finset.sum_congr rfl
    intro i _
    unfold r
    simp only [mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 4),
      Real.strictAntiOn_cos.lt_iff_gt hθ (hw' i)]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

end Lee.Phase

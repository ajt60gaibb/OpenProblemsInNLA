import Lee.WmDefs

/-! The three projective transformations are orthogonal on the underlying real space. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ComplexConjugate

private theorem preserves_of (f : V → V)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (hw : ∀ z, ballWeight (f z) = ballWeight z) : Preserves f :=
  ⟨⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul }, rfl⟩, hw⟩

theorem turn_preserves (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) : Preserves (turn a t) := by
  apply preserves_of
  · intro x y
    apply Prod.ext <;> simp [turn, J] <;> ring
  · intro r x
    apply Prod.ext <;> simp [turn, J, Complex.real_smul] <;> ring
  · intro z
    have hu : normSq a = 1 := by rw [normSq_eq_norm_sq, ha, one_pow]
    have hcross :
        (Real.cos t : ℂ) * z.1 * conj ((Real.sin t : ℂ) * a * conj z.2)
          = (Real.cos t : ℂ) * z.2 * conj ((Real.sin t : ℂ) * a * conj z.1) := by
      simp only [map_mul, starRingEnd_self_apply]
      ring
    simp only [ballWeight, turn, J, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_neg, ← sub_eq_add_neg, ← normSq_eq_norm_sq, normSq_add, normSq_sub,
      normSq_mul, normSq_conj, normSq_ofReal, hu, hcross]
    linear_combination (normSq z.1 + normSq z.2) * Real.cos_sq_add_sin_sq t

theorem diag_preserves (a : ℂ) (ha : ‖a‖ = 1) : Preserves (diag a) := by
  apply preserves_of
  · intro x y
    apply Prod.ext <;> simp [diag, mul_add]
  · intro r x
    apply Prod.ext <;> simp [diag, Complex.real_smul]
    ring
  · intro z
    simp [ballWeight, diag, ha]

theorem center_preserves (a : ℂ) (ha : ‖a‖ = 1) : Preserves (center a) := by
  apply preserves_of
  · intro x y
    apply Prod.ext <;> simp [center] <;> ring
  · intro r x
    apply Prod.ext <;> simp [center, Complex.real_smul] <;> ring
  · intro z
    have hden : ‖(Real.sqrt 2 : ℂ)‖^2 = (2 : ℝ) := by
      rw [← normSq_eq_norm_sq, normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    simp only [ballWeight, center, norm_div, div_pow, norm_mul, ha, one_mul, hden,
      ← normSq_eq_norm_sq, normSq_add, normSq_sub]
    ring

end Lee.Phase.Wt

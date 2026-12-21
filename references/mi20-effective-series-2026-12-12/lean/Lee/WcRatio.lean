import Lee.WtDefs

/-! Estimates in the affine chart of the unit three-sphere. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ComplexConjugate

theorem J_norm_le {z : V} (hz : ‖z.1‖^2 + ‖z.2‖^2 = 1) : ‖J z‖ ≤ 1 := by
  simp only [Prod.norm_def, J, norm_conj, norm_neg, max_le_iff]
  constructor <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

theorem ratio_bound {z : V} (hz : ‖z.1‖^2 + ‖z.2‖^2 = 1) (hn : z.1 ≠ 0)
    (hr : ‖z.2 / z.1‖ ≤ 3/2) (v : V) (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (fun w : V => w.2 / w.1) z v‖ ≤ 5 := by
  have hd : fderiv ℝ (fun w : V => w.2 / w.1) z v =
      (v.2 - (z.2 / z.1) * v.1) / z.1 := by
    have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).mul
      ((hasFDerivAt_inv' (𝕜 := ℝ) hn).comp z hasFDerivAt_fst)
    rw [show (fun w : V => w.2 / w.1) = Prod.snd * (Inv.inv ∘ Prod.fst) from
        funext (fun w => div_eq_mul_inv _ _), hh.fderiv]
    change z.2 * (-(z.1⁻¹ * v.1 * z.1⁻¹)) + z.1⁻¹ * v.2 = _
    simp only [div_eq_mul_inv]
    ring
  have hp := norm_pos_iff.mpr hn
  have h1 : 1/2 ≤ ‖z.1‖ := by
    have h2 := (div_le_iff₀ hp).mp (norm_div z.2 z.1 ▸ hr)
    have h3 := pow_le_pow_left₀ (norm_nonneg z.2) h2 2
    nlinarith
  rw [Prod.norm_def, max_le_iff] at hv
  rw [hd, norm_div, div_le_iff₀ hp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h4 := mul_le_mul hr hv.1 (norm_nonneg _) (by norm_num)
  linarith [hv.2]

end Lee.Phase.Wt

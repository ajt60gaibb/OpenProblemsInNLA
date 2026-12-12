import Lee.WtDefs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compactness of the two-sphere product and its tangential rotations. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ComplexConjugate

theorem compact_U : IsCompact U := by
  refine (isCompact_closedBall (0:X) 1).of_isClosed_subset ?_ ?_
  · change IsClosed ({z : X | ‖z.1.1‖^2 + ‖z.1.2‖^2 = 1} ∩
        {z : X | ‖z.2.1‖^2 + ‖z.2.2‖^2 = 1})
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · have hb (v : V) (h : ‖v.1‖^2 + ‖v.2‖^2 = 1) : ‖v‖ ≤ 1 := by
      rw [Prod.norm_def, max_le_iff]
      constructor <;> nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨hb _ hz.1, hb _ hz.2⟩

private theorem turn_norm (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (z : V) :
    ‖(turn a t z).1‖^2 + ‖(turn a t z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  have ha' : normSq a = 1 := by rw [← Complex.sq_norm, ha, one_pow]
  have hc : ((Real.cos t : ℂ) * z.1 * (conj ((Real.sin t : ℂ)*a) * z.2)) =
       (Real.cos t : ℂ) * z.2 * (conj ((Real.sin t : ℂ)*a) * z.1) := by ring
  simp only [turn, J, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Complex.sq_norm, normSq_add]
  simp only [map_mul, normSq_ofReal, normSq_conj, map_neg, normSq_neg, starRingEnd_self_apply,
    ha', mul_neg, Complex.neg_re, Complex.conj_ofReal]
  simp only [map_mul, Complex.conj_ofReal] at hc
  rw [hc]
  linear_combination (normSq z.1 + normSq z.2) * Real.sin_sq_add_cos_sq t

theorem rot_mem (i : Bool) (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) {z : X} (hz : z ∈ U) :
    rot i a t z ∈ U := by
  cases i <;> simp [rot, U, turn_norm a ha, hz.1, hz.2]

theorem rot_zero (i : Bool) (a : ℂ) (z : X) : rot i a 0 z = z := by
  cases i <;> simp [rot, turn]

def turnVelocity (a : ℂ) (t : ℝ) (z : V) : V :=
  ((-Real.sin t : ℝ) : ℂ) • z + ((Real.cos t : ℂ) * a) • J z

def rotVelocity (i : Bool) (a : ℂ) (t : ℝ) (z : X) : X :=
  if i then (0,turnVelocity a t z.2) else (turnVelocity a t z.1,0)

private theorem deriv_turn (a : ℂ) (t : ℝ) (z : V) :
    HasDerivAt (fun s => turn a s z) (turnVelocity a t z) t :=
  ((Real.hasDerivAt_cos t).ofReal_comp.smul_const z).add
    (((Real.hasDerivAt_sin t).ofReal_comp.mul_const a).smul_const (J z))

theorem rot_hasDerivAt (i : Bool) (a : ℂ) (t : ℝ) (z : X) :
    HasDerivAt (fun s => rot i a s z) (rotVelocity i a t z) t := by
  cases i
  · exact (deriv_turn a t z.1).prodMk (hasDerivAt_const t z.2)
  · exact (hasDerivAt_const t z.1).prodMk (deriv_turn a t z.2)

theorem rotVelocity_zero (i : Bool) (a : ℂ) (z : X) :
    rotVelocity i a 0 z = a • T i z := by
  cases i <;> simp [rotVelocity, turnVelocity, T, Prod.smul_mk]

theorem rot_deriv_at_zero (i : Bool) (a : ℂ) (z : X) :
    HasDerivAt (fun t => rot i a t z) (a • T i z) 0 := by
  rw [← rotVelocity_zero]
  exact rot_hasDerivAt i a 0 z

theorem continuous_rot (i : Bool) (a : ℂ) :
    Continuous (Function.uncurry (rot i a)) := by
  change Continuous (fun x : ℝ × X => rot i a x.1 x.2)
  cases i <;> simp only [rot, turn, J, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem continuous_rotVelocity (i : Bool) (a : ℂ) :
    Continuous (Function.uncurry (rotVelocity i a)) := by
  change Continuous (fun x : ℝ × X => rotVelocity i a x.1 x.2)
  cases i <;> simp only [rotVelocity, turnVelocity, J, Bool.false_eq_true,
    ↓reduceIte] <;> fun_prop

end Lee.Phase.Wt

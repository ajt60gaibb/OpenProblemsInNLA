import Lee.WpDef
import Lee.WtDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Holomorphic polynomials on the two coordinate pairs. The four corner
monomials furnish a strictly positive regularization on the two spheres. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ContDiff ComplexConjugate

theorem holo_L_zero {f : F} (hf : Differentiable ℂ f) (i : Bool) (z : X) :
    L i f z = 0 := by
  rw [L, (hf z).fderiv_restrictScalars ℝ]
  change ((fderiv ℂ f z) (T i z) + I * (fderiv ℂ f z) (I • T i z)) / 2 = 0
  rw [map_smul, smul_eq_mul, ← mul_assoc, I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

theorem wp_contDiff_B (i : Bool) {f : F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (B i f) := by
  have hh : ContDiff ℝ ∞ (fun z => conj (f z)) := Complex.conjCLE.contDiff.comp hf
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fun z => conj (f z))) := hh.fderiv_right (by simp)
  have ht := contDiff_T i
  exact Complex.conjCLE.contDiff.comp
    (((hd.clm_apply ht).add (contDiff_const.mul (hd.clm_apply (ht.const_smul I)))).div_const _)

theorem wp_homog_smooth {n : ℕ} (G : Coeff n) : ContDiff ℝ ∞ (homog G) := by
  unfold homog
  fun_prop

theorem wp_homog_holo {n : ℕ} (G : Coeff n) : Differentiable ℂ (homog G) := by
  unfold homog
  fun_prop

def corner (n : ℕ) (u : Bool × Bool) : F := fun z =>
  (if u.1 then z.1.1 else z.1.2)^n * (if u.2 then z.2.1 else z.2.2)^n

def bundle {n : ℕ} (G : Coeff n) (η : ℝ) : Option (Bool × Bool) → F
  | none => homog G
  | some u => fun z => (Real.sqrt η : ℂ) * corner n u z

theorem corner_smooth (n : ℕ) (u : Bool × Bool) : ContDiff ℝ ∞ (corner n u) := by
  rcases u with ⟨i,j⟩
  cases i <;> cases j <;> unfold corner <;> simp <;> fun_prop

theorem corner_holo (n : ℕ) (u : Bool × Bool) : Differentiable ℂ (corner n u) := by
  rcases u with ⟨i,j⟩
  cases i <;> cases j <;> unfold corner <;> simp <;> fun_prop

theorem corner_equiv (n : ℕ) (u : Bool × Bool) : Equiv n (corner n u) := by
  intro a b _ _ z _
  rcases u with ⟨i,j⟩
  cases i <;> cases j <;> simp [corner, mul_pow] <;> ring

theorem edge_pos (n : ℕ) (u : V) (hu : ‖u.1‖^2 + ‖u.2‖^2 = 1) : 0 < edge n u := by
  unfold edge
  by_cases h : u.1 = 0
  · have hh : u.2 ≠ 0 := by intro hh; simp [h,hh] at hu
    positivity
  · positivity

theorem edges_pos (n : ℕ) {z : X} (hz : z ∈ U) : 0 < edges n z :=
  mul_pos (edge_pos n z.1 hz.1) (edge_pos n z.2 hz.2)

theorem mass_pos {n : ℕ} (G : Coeff n) {η : ℝ} (hη : 0 < η) {z : X} (hz : z ∈ U) :
    0 < mass G η z :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hη (edges_pos n hz))

theorem edges_eq (n : ℕ) : edges n = sumSq (corner n) := by
  funext z
  simp only [edges, edge, sumSq, Fintype.sum_prod_type, Fintype.sum_bool, corner,
    Bool.false_eq_true, ite_false, ite_true, norm_mul, norm_pow, mul_pow]
  simp only [Nat.mul_comm 2 n, pow_mul]
  ring

theorem mass_eq {n : ℕ} (G : Coeff n) {η : ℝ} (hη : 0 ≤ η) :
    mass G η = sumSq (bundle G η) := by
  funext z
  rw [mass, edges_eq, sumSq, sumSq, Fintype.sum_option, Finset.mul_sum]
  simp only [bundle, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hη]

theorem sumSq_smooth {ι : Type} [Fintype ι] {f : ι → F} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (sumSq f) :=
  ContDiff.sum (fun i _ => (hf i).norm_sq ℂ)

theorem sumSq_equiv {ι : Type} [Fintype ι] {n : ℕ} {f : ι → F}
    (hf : ∀ i, Equiv n (f i)) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z : X)
    (hz : z ∈ U) : sumSq f (a • z.1, b • z.2) = sumSq f z := by
  unfold sumSq
  apply Finset.sum_congr rfl
  intro i _
  simp [hf i a b ha hb z hz, norm_pow, ha, hb]

end Lee.Phase.Wt

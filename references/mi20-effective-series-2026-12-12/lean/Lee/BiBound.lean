import Lee.BiDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! The numerical range of a strict contraction lies inside the open disk.
The scalar disk inequality then makes the regularized determinant zero-free
on a neighborhood of the distinguished boundary. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Matrix WithLp
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace

theorem bidet_origin (H : ℕ) {N : ℕ} (T : Mat N) : bidet H T 0 0 = 1 := by
  simp [bidet]

private theorem disk_ineq {m : ℝ} {c u v : ℂ}
    (hc : ‖c‖ < m) (hu : ‖u‖ < 1) (hv : ‖v‖ ≤ 1) :
    (1+u*v)*(m:ℂ) + u*c + v*conj c ≠ 0 := by
  have he : ‖(m:ℂ) + u*c‖^2 - ‖u*(m:ℂ) + conj c‖^2 =
      (1-‖u‖^2)*(m^2-‖c‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h₁ : 0 < 1 - ‖u‖^2 := by nlinarith [norm_nonneg u]
  have h₂ : 0 < m^2 - ‖c‖^2 := by nlinarith [norm_nonneg c]
  intro hz
  have heq : (m:ℂ) + u*c = -(v * (u*(m:ℂ) + conj c)) := by linear_combination hz
  have hle : ‖(m:ℂ) + u*c‖ ≤ ‖u*(m:ℂ) + conj c‖ := by
    rw [heq, norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hv
  apply not_le_of_gt (mul_pos h₁ h₂)
  rw [← he]
  exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hle 2)

private theorem contractive {N : ℕ} {A B : Mat N} (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) :
    ‖tmat A B‖ < 1 := by
  rw [tmat, norm_smul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  have hs := norm_sub_le A (Complex.I • B)
  rw [norm_smul, Complex.norm_I, one_mul] at hs
  linarith

theorem radial_bound {H : ℕ} (hH : 4 ≤ H) {x : ℂ} (hx : ‖x‖ ≤ R H) :
    ‖(rad H : ℂ) * x‖ < 1 := by
  have h : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hh : (0:ℝ) < H := by linarith
  have hp : 0 < pad H := by unfold pad; positivity
  have hl : pad H ≤ 1/4 := by
    unfold pad
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hr : rad H = 1 - 4*pad H := by unfold rad pad; ring
  have hn : 0 ≤ rad H := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx hn)
  rw [hr,R]
  nlinarith

private theorem contractive_det {N : ℕ} (T : Mat N) (hn : ‖T‖ < 1)
    {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ ≤ 1) :
    ((1+u*v) • (1 : Mat N) + u • T + v • Tᴴ).det ≠ 0 := by
  intro hz
  obtain ⟨w,hw,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let ξ := toLp 2 w
  let η := toLp 2 (T *ᵥ w)
  let c := star w ⬝ᵥ T *ᵥ w
  have hw' : ξ ≠ 0 := by
    intro he
    exact hw (toLp_injective 2 (he.trans (toLp_zero 2).symm))
  have hm : 0 < ‖ξ‖ := norm_pos_iff.mpr hw'
  have ht : ‖η‖ ≤ ‖T‖ * ‖ξ‖ := T.l2_opNorm_mulVec ξ
  have hlt : ‖η‖ < ‖ξ‖ := ht.trans_lt (mul_lt_of_lt_one_left hm hn)
  have hc : ‖c‖ < ‖ξ‖^2 := by
    rw [show c = ⟪ξ, η⟫_ℂ from dotProduct_comm _ _, sq]
    exact (norm_inner_le_norm ξ η).trans_lt (mul_lt_mul_of_pos_left hlt hm)
  have hs : star w ⬝ᵥ w = ((‖ξ‖^2 : ℝ) : ℂ) := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
    simp [ξ]
  have hb : star w ⬝ᵥ Tᴴ *ᵥ w = conj c := by
    rw [dotProduct_mulVec, ← star_mulVec, Matrix.star_dotProduct]
    rfl
  have ha := congrArg (fun z => star w ⬝ᵥ z) hzero
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_zero, smul_eq_mul, hs, hb] at ha
  exact (disk_ineq hc hu hv) ha

theorem bidet_nonzero {H N : ℕ} (hH : 4 ≤ H) {A B : Mat N}
    (_ha : A.IsHermitian) (_hb : B.IsHermitian) (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1)
    (x y : ℂ) (hx : ‖x‖ ≤ R H) (hy : ‖y‖ ≤ R H) : bidet H (tmat A B) x y ≠ 0 := by
  rw [bidet, show (rad H : ℂ)^2 * x*y = (rad H * x)*(rad H * y) by ring]
  exact contractive_det _ (contractive hna hnb) (radial_bound hH hx) (radial_bound hH hy).le

end Lee.Phase

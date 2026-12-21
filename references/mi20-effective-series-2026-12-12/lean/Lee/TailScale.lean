import Lee.RawPencil
import Lee.TailBasic

/-!
Normalize the linear and quadratic terms of a pencil separately. A change
of the direction variables recovers the original spectral thresholds.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem scale_order {H L : ℕ} (hH : 4 ≤ H) (hL : 5 ≤ L) :
    10^8 * H^5 ≤ 2 * (10^6 * H)^L := by
  have hh : 0 < H := by omega
  calc
    _ ≤ (10^6 * H)^5 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (10^6 * H)^L := Nat.pow_le_pow_right (by positivity) hL
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

private theorem scale_normalize {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {d : ℝ} (hd : 0 < d) (ha : ‖A‖ ≤ d) : ‖d⁻¹ • A‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
    inv_mul_le_iff₀ hd, mul_one]
  exact ha

private theorem scale_restore {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {d : ℝ} (hd : 0 < d) (ha : ‖A‖ ≤ 4) : ‖d • A‖ ≤ 4*d := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_comm 4 d]
  exact mul_le_mul_of_nonneg_left ha hd.le

private theorem scale_direction {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    {C D : Matrix (Fin k) (Fin k) ℂ} {u v e E : ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hu : 0 < u) (hv : 0 < v) (he : e ≤ E) (h : Directional A B C D 1 1 e) :
    Directional (u • A) (v • B) (u • C) (v • D) u v E := by
  intro a b t
  have ht := h (a*u) (b*v) t
  rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hv, mul_one, mul_one] at ht
  simp only [smul_smul]
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num)) _))
  apply tail_anti ((ha.smul (by simp [IsSelfAdjoint])).add (hb.smul (by simp [IsSelfAdjoint])))
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity)) _

/-- An approximation theorem for pairs of Hermitian contractions yields
the scaled pencil estimate for a Hermitian matrix and a positive square. -/
theorem scale_pencil (h : PencilTheorem) : ScaledPencil := by
  intro s hs hs' x d hx hn
  obtain ⟨hd,hq,hz⟩ := hx
  let H := ⌈(1/s)^2⌉₊
  have hh : (1/s)^2 ≤ (H:ℝ) := Nat.le_ceil _
  have hH : 4 ≤ H := by
    have hu : (2:ℝ) ≤ 1/s := (le_one_div (by norm_num) hs).mpr hs'
    have h4 : (4:ℝ) ≤ H := by nlinarith
    exact_mod_cast h4
  have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have he : 1/(H:ℝ) ≤ s^2 := by
    rw [one_div_le hH0 (by positivity)]
    simpa only [div_pow, one_pow] using hh
  have hd2 : 0 < d^2 := by positivity
  have hzz : (x.Z*x.Z).IsHermitian := by
    rw [← sq]
    exact x.hZ.isHermitian.pow 2
  have hz2 : ‖x.Z*x.Z‖ ≤ d^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hz hz (norm_nonneg _) hd.le)
  let A := d⁻¹ • x.Q
  let B := (d^2)⁻¹ • (x.Z*x.Z)
  have hA : A.IsHermitian := x.hQ.smul (by simp [IsSelfAdjoint])
  have hB : B.IsHermitian := hzz.smul (by simp [IsSelfAdjoint])
  obtain ⟨k,C,D,hk,hk',hC,hD,hc,hd',h₁,h₂⟩ :=
    h H hH x.n hn A B hA hB (scale_normalize hd hq) (scale_normalize hd2 hz2)
  refine ⟨k,d • C,d^2 • D,hk,?_,hC.smul (by simp [IsSelfAdjoint]),
    hD.smul (by simp [IsSelfAdjoint]),scale_restore hd hc,scale_restore hd2 hd',?_,?_⟩
  · exact hk'.trans (scale_order (H:=⌈(1/s)^2⌉₊) hH (L:=1000000) (by decide))
  · simpa only [A, B, smul_inv_smul₀ hd.ne', smul_inv_smul₀ hd2.ne'] using
      scale_direction hA hB hd hd2 he h₁
  · simpa only [A, B, smul_inv_smul₀ hd.ne', smul_inv_smul₀ hd2.ne'] using
      scale_direction hC hD hd hd2 he h₂

end Lee.Cert

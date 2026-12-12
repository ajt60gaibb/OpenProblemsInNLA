import Lee.TailBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Error from the unweighted part of the argument and the single-root
rounding error in counting alternating zeros. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Block Matrix Real
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {N K n : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}

theorem phase_average_error {k d H t B Y : ℝ} (hk : 2 ≤ k) (hH : 0 < H)
    (hd : d = H * k) (ht : 0 ≤ t ∧ t ≤ 1) (hb : 0 ≤ B ∧ B ≤ 1)
    (hy : |Y - (k*t + (d-k)*B)| ≤ 1) :
    |Y / d - B| + 1/(8*H) ≤ 2*(1/H) := by
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < d := hd.symm ▸ mul_pos hH hk0
  have hb' : |t-B| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h : |Y - d*B| ≤ 1+k := by
    calc
      _ = |(Y - (k*t + (d-k)*B)) + k*(t-B)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hy (by
        rw [abs_mul, abs_of_pos hk0]
        exact (mul_le_mul_of_nonneg_left hb' hk0.le).trans_eq (mul_one k)))
  calc
    _ = |Y - d*B| / d + 1/(8*H) := by
      rw [← abs_of_pos hd0, ← abs_div, abs_of_pos hd0, sub_div, mul_div_cancel_left₀ B hd0.ne']
    _ ≤ (1+k)/d + 1/(8*H) := add_le_add_left (div_le_div_of_nonneg_right h hd0.le) _
    _ ≤ _ := by rw [hd]; field_simp; linarith

theorem phase_count_range (hx : X.IsHermitian) (z : ℝ) :
    0 ≤ tail X z ∧ tail X z ≤ N := by
  rw [tail, spectralSum_eq _ hx]
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  · have hh : (∑ _ : Fin N, (1 : ℝ)) = N := by simp
    rw [← hh]
    exact Finset.sum_le_sum fun _ _ => by split <;> norm_num

theorem phase_support_left (hx : X.IsHermitian) {z : ℝ} (hz : z < -‖X‖) :
    tail X z = N := by
  rw [tail, spectralSum_eq _ hx]
  have hh (i : Fin N) : z < hx.eigenvalues i := by
    let : Nonempty (Fin N) := ⟨i⟩
    have hu := spectrum.norm_le_norm_of_mem (hx.eigenvalues_mem_spectrum_real i)
    rw [Real.norm_eq_abs] at hu
    exact hz.trans_le (abs_le.mp hu).1
  simp [hh]

theorem phase_threshold {z : ℝ} (hz : -4 ≤ z ∧ z ≤ 4) :
    ∃ θ : ℝ, θ ∈ Set.Icc (0:ℝ) π ∧ 4 * cos θ = z := by
  refine ⟨arccos (z/4), ⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
  rw [cos_arccos (by linarith) (by linarith)]
  ring

end Lee.Cert

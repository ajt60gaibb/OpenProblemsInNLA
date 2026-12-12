import Lee.TailScale
import Lee.TailClip
import Lee.TailCompare

/-! Passage from Hermitian pencil approximation to a pencil with a
positive semidefinite quadratic term. The same clipped pencil works in
every direction. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem bad_tail {x : Input} {d s : ℝ} {k : ℕ} (hk : 0 < k)
    {C D : Matrix (Fin k) (Fin k) ℂ}
    (h : Directional C D x.Q (x.Z*x.Z) d (d^2) (s^2)) :
    tail (-D) (2*d^2*s^2) ≤ 2*s^2*k := by
  have hi := h 0 (-1) (d^2*s^2)
  have hz : tail (-(x.Z*x.Z)) (d^2*s^2) ≤ 0 := by
    have hu : 0 ≤ x.Z*x.Z := by rw [← sq]; exact (x.hZ.pow 2).nonneg
    have h₀ : tail (0 : Matrix (Fin x.n) (Fin x.n) ℂ) (d^2*s^2) = 0 :=
      tail_zero_of_bound isHermitian_zero (by rw [norm_zero]; positivity)
    exact (tail_mono (Matrix.nonneg_iff_posSemidef.mp hu).isHermitian.neg
      isHermitian_zero (neg_nonpos.mpr hu) _).trans h₀.le
  rw [zero_smul, neg_one_smul, zero_add, abs_zero, zero_mul, zero_add, abs_neg, abs_one,
    one_mul, show d^2*s^2 + d^2*s^2 = 2*d^2*s^2 by ring, zero_smul, neg_one_smul, zero_add] at hi
  apply (div_le_iff₀ (show (0:ℝ) < k by exact_mod_cast hk)).mp
  exact hi.trans (add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg _)))

private theorem normalize_clip {a b s : ℝ} {k : ℕ} (hk : 0 < k)
    (h : a ≤ b + 2*s^2*k) : a / k ≤ b / k + 2*s^2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne']
  exact h

theorem approx_of_scaled_pencil (h : ScaledPencil) : PencilApproximation := by
  intro s hs hs' x d hx hn
  obtain ⟨k,C,D,hk,hk',hC,hD,hc,hd,h₁,h₂⟩ := h s hs hs' x d hx hn
  obtain ⟨Z,hz,hnz,hz'⟩ := clip C D hC hD hx.1 hs hd (bad_tail hk h₂)
  let y : Input := ⟨k,C,Z,hC,hz⟩
  refine ⟨y,hk,hk',⟨mul_pos (by norm_num) hx.1,hc,hnz⟩,?_,?_⟩
  · intro a b t
    change tail (a • x.Q + b • (x.Z*x.Z)) _ / x.n ≤ tail (a • C + b • (Z*Z)) t / k + 4*s^2
    rw [show t + (|a| * d + 3*|b| * d^2)*s^2 =
      (t+2*|b| * d^2*s^2) + (|a| * d + |b| * d^2)*s^2 by ring]
    have hi := h₁ a b (t+2*|b| * d^2*s^2)
    have hj := normalize_clip hk (hz' a b t).1
    linarith only [hi,hj]
  · intro a b t
    change tail (a • C + b • (Z*Z)) _ / k ≤ tail (a • x.Q + b • (x.Z*x.Z)) t / x.n + 4*s^2
    rw [show t + (|a| * d + 3*|b| * d^2)*s^2 =
      (t + (|a| * d + |b| * d^2)*s^2) + 2*|b| * d^2*s^2 by ring]
    have hi := h₂ a b t
    have hj := normalize_clip hk (hz' a b (t + (|a| * d + |b| * d^2)*s^2)).2
    linarith only [hi,hj]

theorem approx_of_pencil (h : PencilTheorem) : PencilApproximation :=
  approx_of_scaled_pencil (scale_pencil h)

end Lee.Cert

import TR29.Series

/-! Clearing the linear chart denominators in the formal matrix moment expansion. -/

noncomputable section

namespace NLA.TR29

open PowerSeries

private theorem cancel_kernel (z a : ℂ) (d : ℕ) (hd : 0 < d) :
    (X + C z) * (C (a * z ^ d) * TR29.geometricKernel z) = C (a * z ^ (d + 1)) := by
  by_cases hz : z = 0
  · subst z
    simp [hd.ne']
  have hfactor : (X + C z : PowerSeries ℂ) = C z * (1 + C z⁻¹ * X) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul, add_comm]
  rw [hfactor]
  calc
    _ = (C z * C (a * z ^ d)) *
          ((1 + C z⁻¹ * X) * TR29.geometricKernel z) := by ring
    _ = C (a * z ^ (d + 1)) := by
      rw [TR29.geometric_kernel_identity ℂ z, mul_one, ← map_mul, pow_succ]
      congr 1
      ring

/-- The formal matrix with every chart denominator cleared. -/
def clearedSeries {r q : ℕ} (d : ℕ) (z : Fin r → ℂ)
    (M : Fin r → Matrix (Fin q) (Fin q) ℂ) : TR29.SeriesMatrix ℂ q := fun i j =>
  ∑ l, C (M l i j * z l ^ (d + 1)) * ∏ m ∈ Finset.univ.erase l, (X + C (z m))

/-- The cleared matrix has nonzero determinant under the nonzero first-moment hypothesis. -/
theorem clearedSeries_det_ne_zero {r q d : ℕ} (hd : 1 ≤ d) (z : Fin r → ℂ)
    (M : Fin r → Matrix (Fin q) (Fin q) ℂ) (hfirst : (TR29.matrixMoment z M 1).det ≠ 0)
    (hvanish : ∀ e : ℕ, 1 < e → e ≤ d → TR29.matrixMoment z M e = 0) :
    (clearedSeries d z M).det ≠ 0 := by
  classical
  let D : PowerSeries ℂ := ∏ l, (X + C (z l))
  have hD : D ≠ 0 := by
    unfold D
    apply Finset.prod_ne_zero_iff.mpr
    intro l _ h
    have h₁ := congrArg (PowerSeries.coeff (R := ℂ) 1) h
    simp at h₁
  have hM := (TR29.matrix_moment_leading ℂ r q d 1 le_rfl hd z M hfirst hvanish).determinant_nonzero
  have heq : D • TR29.momentSeries d z M = (X : PowerSeries ℂ) • clearedSeries d z M := by
    apply Matrix.ext
    intro i j
    change D * (X * ∑ l, C (M l i j * z l ^ d) * TR29.geometricKernel (z l)) = _
    rw [mul_left_comm D X]
    congr 1
    simp only [clearedSeries, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hDl : D = (∏ m ∈ Finset.univ.erase l, (X + C (z m))) * (X + C (z l)) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ l)).symm
    rw [hDl, mul_assoc, cancel_kernel _ _ _ (by omega), mul_comm]
  intro hz
  have hdet := congrArg Matrix.det heq
  simp only [Matrix.det_smul, hz, mul_zero] at hdet
  exact (mul_ne_zero (pow_ne_zero _ hD) hM) hdet

end NLA.TR29

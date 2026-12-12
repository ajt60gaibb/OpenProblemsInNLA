import Lee.Compare
import Lee.Normalized

/-!
Comparison with the quadratic problem. A tuple attaining the square bound
at order m gives a lower bound at every larger order.
-/
set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20 NLA.MI20.Internal

variable {m n : ℕ} {p : ℝ}

/-- The sharp finite-order comparison, written with squares. -/
theorem schatten_sq_le_dim_hs (hp : 1 ≤ p) (hp' : p ≤ 2)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p A ^ 2 ≤ (n:ℝ) ^ (2/p-1) * schattenNorm 2 A ^ 2 := by
  have hp0 := zero_lt_one.trans_le hp
  have hq : 1 ≤ 2 / p := (one_le_div hp0).mpr hp'
  have he : p * (2/p) = 2 := mul_div_cancel₀ _ hp0.ne'
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i => singularValue A i ^ p) hq
    (fun i _ => Real.rpow_nonneg (singularValue_nonneg A i) p)
  simp only [← schatten_pow_sum hp0, ← Real.rpow_mul (schattenNorm_nonneg p A),
    ← Real.rpow_mul (singularValue_nonneg A _), he, Finset.card_univ, Fintype.card_fin] at h
  rw [← schatten_pow_sum (show (0:ℝ) < 2 by norm_num)] at h
  simpa only [Real.rpow_two] using h

theorem square_lower (hm : 1 ≤ m) (hmn : m ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (example2 : ∃ A : Tuple m m, 0 < den 2 A ∧
      num 2 A ^ 2 = ((1 + Real.sqrt (m:ℝ)) / 2) * den 2 A ^ 2) :
    ((1 + Real.sqrt (m:ℝ)) / 2) ^ (p/2) * (m:ℝ) ^ (p/2-1) ≤ fixed m n p ^ p := by
  obtain ⟨A,hA,h2⟩ := example2
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hp0 := zero_lt_one.trans_le hp
  have hf : 0 ≤ fixed m n p := zero_le_one.trans (one_le_fixed hm (hm.trans hmn) hp hp')
  have hnum : num 2 A ≤ fixed m n p * den p A :=
    (hs_le_schatten hp hp' _).trans ((fixed_bound hm hp hp' A).trans
      (mul_le_mul_of_nonneg_right (fixed_mono hm hp hp' hmn) (den_nonneg p A)))
  have hden : den p A ^ 2 ≤ (m:ℝ) ^ (2/p-1) * den 2 A ^ 2 :=
    schatten_sq_le_dim_hs hp hp' _
  have hs : (1 + Real.sqrt (m:ℝ)) / 2 ≤ fixed m n p ^ 2 * (m:ℝ) ^ (2/p-1) := by
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hA)
    rw [← h2, mul_assoc]
    exact (pow_le_pow_left₀ (num_nonneg 2 A) hnum 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hden (sq_nonneg _))
  have hs' : ((1 + Real.sqrt (m:ℝ)) / 2) * (m:ℝ) ^ (1-2/p) ≤ fixed m n p ^ 2 := by
    rw [← neg_sub, Real.rpow_neg hm0.le, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hm0 _)).mpr hs
  have h := Real.rpow_le_rpow (by positivity) hs' (show 0 ≤ p/2 by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm0.le,
    show (1 - 2 / p) * (p / 2) = p / 2 - 1 by field_simp,
    ← Real.rpow_two, ← Real.rpow_mul hf, mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h
  exact h

end Lee

import Lee.Basic

/-!
Comparison with the Hilbert–Schmidt norm via monotonicity in the exponent.
The estimates also hold for the empty matrix.
-/

set_option autoImplicit false
namespace Lee
open NLA.MI20 NLA.MI20.Internal

variable {n : ℕ} {p q : ℝ}

theorem schatten_pow_sum (hp : 0 < p) (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p A ^ p = ∑ i, singularValue A i ^ p := by
  unfold schattenNorm
  rw [one_div]
  exact Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (singularValue_nonneg A i) p) hp.ne'

theorem singularValue_le_schatten (hp : 0 < p) (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) : singularValue A i ≤ schattenNorm p A := by
  rw [← Real.rpow_le_rpow_iff (singularValue_nonneg A i) (schattenNorm_nonneg p A) hp,
    schatten_pow_sum hp]
  exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (singularValue_nonneg A j) p)
    (Finset.mem_univ i)

/-- The unnormalized Schatten functional is decreasing for positive exponents. -/
theorem schatten_antitone (hp : 0 < p) (hpq : p ≤ q)
    (A : Matrix (Fin n) (Fin n) ℂ) : schattenNorm q A ≤ schattenNorm p A := by
  have hq := hp.trans_le hpq
  have hd := sub_nonneg.mpr hpq
  have he : p + (q - p) = q := add_sub_cancel _ _
  rw [← Real.rpow_le_rpow_iff (schattenNorm_nonneg q A) (schattenNorm_nonneg p A) hq,
    schatten_pow_sum hq]
  calc
    _ ≤ ∑ i, singularValue A i ^ p * schattenNorm p A ^ (q - p) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hs := singularValue_nonneg A i
      have h := Real.rpow_add_of_nonneg hs hp.le hd
      rw [he] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs (singularValue_le_schatten hp A i) hd)
        (Real.rpow_nonneg hs p)
    _ = _ := by
      rw [← Finset.sum_mul, ← schatten_pow_sum hp,
        ← Real.rpow_add_of_nonneg (schattenNorm_nonneg p A) hp.le hd, he]

theorem hs_le_schatten (hp : 1 ≤ p) (hp' : p ≤ 2)
    (A : Matrix (Fin n) (Fin n) ℂ) : schattenNorm 2 A ≤ schattenNorm p A :=
  schatten_antitone (zero_lt_one.trans_le hp) hp' A

theorem schatten_le_dim_hs (hp : 1 ≤ p) (hp' : p ≤ 2)
    (A : Matrix (Fin n) (Fin n) ℂ) : schattenNorm p A ≤ n * schattenNorm 2 A := by
  refine (schatten_antitone zero_lt_one hp A).trans ?_
  rw [schattenNorm_one]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    singularValue_le_schatten ((zero_lt_one.trans_le hp).trans_le hp') A i)

end Lee

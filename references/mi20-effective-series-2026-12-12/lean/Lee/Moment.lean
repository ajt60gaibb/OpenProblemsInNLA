import Lee.Weighted

/-!
A finite dyadic moment for an arbitrary sequence of finite grids.
Every point in every grid has a fixed positive mass, even when it
also belongs to a different grid. This permits simultaneous refinement
and enlargement of the tested matrix orders.
-/

noncomputable section

namespace Lee

variable {α : Type*} (s : ℕ → Finset α) (f : α → ℝ)

/-- The truncated raw moment of order `2^k`. -/
def massMoment (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ x ∈ s i, atomWeight s i * f x ^ (2^k : ℕ)

/-- Take a `2^k`-th root after summing the first `k+1` levels. -/
def moment (k : ℕ) : ℝ :=
  (massMoment s f k) ^ (((2 : ℝ)^k)⁻¹)

theorem massMoment_nonneg (hf : ∀ x, 0 ≤ f x) (k : ℕ) : 0 ≤ massMoment s f k :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (atomWeight_nonneg s i) (pow_nonneg (hf x) _)

theorem moment_nonneg (hf : ∀ x, 0 ≤ f x) (k : ℕ) : 0 ≤ moment s f k :=
  Real.rpow_nonneg (massMoment_nonneg s f hf k) _

theorem moment_pow (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    (moment s f k) ^ (2^k : ℕ) = massMoment s f k := by
  simpa only [moment, Nat.cast_pow, Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow (massMoment_nonneg s f hf k) (show (2^k : ℕ) ≠ 0 by positivity))

theorem moment_le (hf : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, f x ≤ C) (k : ℕ) :
    moment s f k ≤ C := by
  apply le_of_pow_le_pow_left₀ (show (2^k : ℕ) ≠ 0 by positivity) hC
  rw [moment_pow s f hf]
  calc
    massMoment s f k ≤ (∑ i ∈ Finset.range (k+1), ∑ _x ∈ s i, atomWeight s i)
        * C ^ (2^k : ℕ) := by
      simp only [massMoment, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf x) (h x) _) (atomWeight_nonneg s i)
    _ ≤ C ^ (2^k : ℕ) := mul_le_of_le_one_left (pow_nonneg hC _) (atomWeight_mass_le s k)

theorem le_moment (hf : ∀ x, 0 ≤ f x) {i k : ℕ} (hik : i ≤ k)
    {x : α} (hx : x ∈ s i) :
    atomWeight s i ^ (((2 : ℝ)^k)⁻¹) * f x ≤ moment s f k := by
  apply le_of_pow_le_pow_left₀ (show (2^k : ℕ) ≠ 0 by positivity) (moment_nonneg s f hf k)
  have he : (atomWeight s i ^ (((2 : ℝ)^k)⁻¹)) ^ (2^k : ℕ) = atomWeight s i := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (atomWeight_nonneg s i) (show (2^k : ℕ) ≠ 0 by positivity))
  rw [moment_pow s f hf, mul_pow, he]
  calc
    _ ≤ ∑ y ∈ s i, atomWeight s i * f y ^ (2^k : ℕ) :=
      Finset.single_le_sum (fun y _ => mul_nonneg (atomWeight_nonneg s i)
        (pow_nonneg (hf y) _)) hx
    _ ≤ massMoment s f k :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (atomWeight_nonneg s j) (pow_nonneg (hf y) _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))

/-- The subprobability version of the quadratic mean inequality.
The unused mass is allowed to be concentrated at zero. -/
theorem massMoment_sq_le (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    (massMoment s f k)^2 ≤ massMoment s f (k+1) := by
  let t := massMoment s f k
  let m := ∑ i ∈ Finset.range (k+1), ∑ _x ∈ s i, atomWeight s i
  have hm : m ≤ 1 := atomWeight_mass_le s k
  have hlin : 2 * t * t - t^2 * m ≤ massMoment s f (k+1) := by
    calc
      _ = ∑ i ∈ Finset.range (k+1), ∑ x ∈ s i,
          (2*t*(atomWeight s i * f x ^ (2^k : ℕ)) - t^2*atomWeight s i) := by
        simp only [t, m, massMoment, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (k+1), ∑ x ∈ s i,
          atomWeight s i * f x ^ (2^(k+1) : ℕ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
        rw [pow_succ (2 : ℕ), pow_mul]
        nlinarith only [mul_nonneg (atomWeight_nonneg s i) (sq_nonneg (f x ^ (2^k : ℕ) - t))]
      _ ≤ massMoment s f (k+1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ (k+1)))
          (fun j _ _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (atomWeight_nonneg s j) (pow_nonneg (hf x) _))
  change t^2 ≤ _
  nlinarith only [hlin, mul_le_of_le_one_right (sq_nonneg t) hm]

theorem moment_mono (hf : ∀ x, 0 ≤ f x) : Monotone (moment s f) := by
  apply monotone_nat_of_le_succ
  intro k
  apply le_of_pow_le_pow_left₀ (show (2^(k+1) : ℕ) ≠ 0 by positivity)
    (moment_nonneg s f hf (k+1))
  rw [moment_pow s f hf (k+1), pow_succ (2 : ℕ), pow_mul, moment_pow s f hf k]
  exact massMoment_sq_le s f hf k

end Lee

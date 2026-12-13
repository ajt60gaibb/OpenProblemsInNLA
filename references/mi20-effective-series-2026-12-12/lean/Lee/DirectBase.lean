import Lee.Attained
import Lee.PowerMean

/-!
Quantitative finite sampling directly on complex matrix tuples.
Here n is the matrix order and j controls only the error at that order.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Direct
open NLA.MI20
open scoped Matrix ComplexOrder
variable {m n : ℕ} {p : ℝ}

/-- The Hilbert-Schmidt norm of each input is bounded by the Hilbert-Schmidt
norm of the sum of all the moduli. -/
theorem summand_hs (A : Tuple m n) (i : Fin m) : schattenNorm 2 (A i) ≤ den 2 A := by
  let t (j k : Fin m) := (Matrix.trace (matrixAbs (A j) * matrixAbs (A k))).re
  have ht (j k : Fin m) : 0 ≤ t j k :=
    Internal.trace_mul_posSemidef_re_nonneg (matrixAbs_posSemidef _) (matrixAbs_posSemidef _)
  have he : den 2 A ^ 2 = ∑ j, ∑ k, t j k := by
    rw [den, schattenNorm_two_sq, Matrix.conjTranspose_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, (Internal.matrixAbs_isHermitian _).eq,
      Matrix.trace_sum, Complex.re_sum]
    rfl
  apply le_of_sq_le_sq _ (den_nonneg _ _)
  rw [he, schattenNorm_two_sq, ← matrixAbs_mul_self]
  exact (Finset.single_le_sum (f := t i) (fun k _ => ht i k) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun j => ∑ k, t j k)
      (fun j _ => Finset.sum_nonneg fun k _ => ht j k) (Finset.mem_univ i))

theorem sharp_le_m (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    sharp m p ≤ m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let c := (1 + Real.sqrt (m:ℝ))/2
  have hroot : Real.sqrt (m:ℝ) ≤ m :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hm', by nlinarith⟩
  have hc : 1 ≤ c := by
    unfold c
    linarith [Real.one_le_sqrt.mpr hm']
  calc
    _ ≤ c ^ (1 - 1 / p) := sharp_le (Real.rpow_nonneg (zero_le_one.trans hc) _)
      (fun A => mi20_global_hadamard_bound hm hp hp' A)
    _ ≤ c ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hc (sub_le_self _ (by positivity))
    _ ≤ _ := by rw [Real.rpow_one]; unfold c; linarith

def mesh (m n j : ℕ) : ℕ :=
  ⌈2 * (m:ℝ) * n^2 * (1 + 2 * m) / gridTol j⌉₊

def codeCount (m n : ℕ) : ℕ := 6 * m * n^2

theorem grid_card (m n k : ℕ) :
    (grid k m n).card ≤ (k+1) ^ codeCount m n := by
  classical
  unfold grid
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ]
  simp only [TupleCode, FracCode, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [← pow_two, ← pow_mul, ← pow_mul, ← pow_mul]
  have h : (k+1) * ((k+1) * (k+1)) = (k+1)^3 := by ring
  rw [h, ← pow_mul]
  apply le_of_eq
  congr 1
  unfold codeCount
  ring

def power (m n j : ℕ) : ℕ :=
  ⌈(m:ℝ) * codeCount m n * ((mesh m n j + 1 : ℕ) : ℝ) / gridTol j⌉₊

def term (m n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  gridMoment (grid (mesh m n j) m n) (ratio p) (power m n j)

theorem mesh_pos (hm : 1 ≤ m) (hn : 1 ≤ n) (j : ℕ) : 1 ≤ mesh m n j := by
  have := gridTol_pos j
  apply Nat.ceil_pos.mpr
  positivity

theorem power_ne (hm : 1 ≤ m) (hn : 1 ≤ n) (j : ℕ) : power m n j ≠ 0 := by
  apply Nat.ne_of_gt
  apply Nat.ceil_pos.mpr
  have := gridTol_pos j
  unfold codeCount
  positivity

theorem size (m n j : ℕ) :
    (m:ℝ) * Real.log (grid (mesh m n j) m n).card ≤ power m n j * gridTol j :=
  grid_size_le (grid_nonempty ..) (grid_card ..) (Nat.cast_nonneg _) (gridTol_pos j) (Nat.le_ceil _)

theorem mesh_loss (hm : 1 ≤ m) (hn : 1 ≤ n) (j : ℕ) :
    (m:ℝ) * n * (2 * n / (mesh m n j : ℝ)) * (1+2*m) ≤ gridTol j := by
  have hk : (0:ℝ) < mesh m n j := by exact_mod_cast mesh_pos hm hn j
  have h : 2 * (m:ℝ) * n^2 * (1 + 2 * m) / gridTol j ≤ mesh m n j := Nat.le_ceil _
  rw [div_le_iff₀ (gridTol_pos j)] at h
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hk, mul_comm (gridTol j)]
  convert h using 1
  ring

end Lee.Direct

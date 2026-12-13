import Lee.Uniform

/-!
Extending a matrix by zero preserves its Schatten norm and commutes with the
matrix absolute value. Thus the supremum at order k alone is the supremum
for all orders up to k.
-/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20 Matrix Set Filter Topology
open scoped Matrix ComplexOrder

variable {m n k : ℕ} {p : ℝ}

/-- The coordinate inclusion of the first n coordinates into k coordinates. -/
def inclusion (h : n ≤ k) : Matrix (Fin k) (Fin n) ℂ :=
  Matrix.of fun i j => if Fin.castLE h j = i then 1 else 0

theorem inclusion_isometry (h : n ≤ k) : (inclusion h)ᴴ * inclusion h = 1 := by
  ext i j
  simp [inclusion, Matrix.mul_apply, Matrix.one_apply, eq_comm]

/-- Add k − n zero rows and zero columns. -/
def pad (h : n ≤ k) (A : Matrix (Fin n) (Fin n) ℂ) :=
  inclusion h * A * (inclusion h)ᴴ

theorem pad_mul (h : n ≤ k) (A B : Matrix (Fin n) (Fin n) ℂ) :
    pad h A * pad h B = pad h (A * B) := by
  unfold pad
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (inclusion h)ᴴ,
    inclusion_isometry, Matrix.mul_one, Matrix.mul_assoc (inclusion h) A B]

theorem pad_gram (h : n ≤ k) (A : Matrix (Fin n) (Fin n) ℂ) :
    (pad h A)ᴴ * pad h A = pad h (Aᴴ * A) := by
  rw [← pad_mul]
  simp [pad, Matrix.mul_assoc]

theorem matrixAbs_pad (h : n ≤ k) (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixAbs (pad h A) = pad h (matrixAbs A) := by
  apply posSemidef_eq_of_sq_eq (matrixAbs_posSemidef _)
    (show (pad h (matrixAbs A)).PosSemidef from
      (matrixAbs_posSemidef A).mul_mul_conjTranspose_same (inclusion h))
  rw [matrixAbs_mul_self, pad_gram, pad_mul, matrixAbs_mul_self]

theorem schattenNorm_pad (h : n ≤ k) (hp : p ≠ 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (pad h A) = schattenNorm p A := by
  have hc : ((pad h A)ᴴ * pad h A).charpoly =
      Polynomial.X ^ (k-n) * (Aᴴ * A).charpoly := by
    rw [pad_gram, pad, Matrix.charpoly_mul_comm_of_le _ _ (by simpa using h),
      ← Matrix.mul_assoc, inclusion_isometry, Matrix.one_mul, Fintype.card_fin, Fintype.card_fin]
  have hr := congr_arg Polynomial.roots hc
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Matrix.charpoly_monic _).ne_zero), Polynomial.roots_X_pow,
      (Matrix.isHermitian_conjTranspose_mul_self (pad h A)).roots_charpoly_eq_eigenvalues,
      (Matrix.isHermitian_conjTranspose_mul_self A).roots_charpoly_eq_eigenvalues] at hr
  have hw := congr_arg (Multiset.map (fun z : ℂ => (Real.sqrt z.re) ^ p)) hr
  simp only [Multiset.map_add, Multiset.nsmul_singleton, Multiset.map_replicate,
    Complex.zero_re, Real.sqrt_zero, Real.zero_rpow hp, Multiset.map_map,
    Function.comp_def, Complex.ofReal_re, RCLike.ofReal_eq_complex_ofReal] at hw
  have hs := congr_arg Multiset.sum hw
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_zero, zero_add] at hs
  unfold schattenNorm
  exact congrArg (fun x : ℝ => x ^ (1 / p)) hs

theorem pad_sum (h : n ≤ k) (A : Tuple m n) :
    (∑ i, pad h (A i)) = pad h (∑ i, A i) := by
  simp [pad, Matrix.mul_sum, Matrix.sum_mul]

theorem ratio_pad (h : n ≤ k) (hp : p ≠ 0) (A : Tuple m n) :
    ratio p (fun i => pad h (A i)) = ratio p A := by
  simp only [ratio, num, den, matrixAbs_pad, pad_sum, schattenNorm_pad h hp]

/-- Sharp constant for matrices of exactly order n. -/
def fixed (m n : ℕ) (p : ℝ) : ℝ :=
  sSup (Set.range (ratio (m := m) (n := n) p))

theorem fixed_eq_sharpThrough (m k : ℕ) (hp : p ≠ 0) :
    fixed m k p = sharpThrough m k p := by
  unfold fixed sharpThrough
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨k,le_rfl,A,rfl⟩
  · rintro ⟨n,h,A,rfl⟩
    exact ⟨_, ratio_pad h hp A⟩

theorem fixed_uniform (hm : 1 ≤ m) :
    TendstoUniformlyOn (fixed m) (sharp m) atTop (Icc 1 2) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (sharpThrough_uniform hm) ε hε] with k hk
  intro p hp
  rw [fixed_eq_sharpThrough m k (ne_of_gt (lt_of_lt_of_le zero_lt_one hp.1))]
  exact hk p hp

end Lee

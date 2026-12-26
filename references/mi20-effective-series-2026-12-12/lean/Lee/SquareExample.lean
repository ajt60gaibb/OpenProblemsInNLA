import Lee.Attained
import Mathlib.Data.Matrix.Basis

/-!
Sharpness at the Hilbert–Schmidt endpoint. Take the positive square root
of an equicorrelation matrix and put each of its rows into the same row of
a separate summand. The moduli sum to the original correlation matrix.
-/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20 Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {m : ℕ}

private theorem gram_example (a : Fin m) (G : Matrix (Fin m) (Fin m) ℂ)
    (hg : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    ∃ A : Tuple m m, (∑ i, matrixAbs (A i)) = G ∧
      num 2 A ^ 2 = (G * Matrix.of (fun _ _ => (1:ℂ))).trace.re := by
  let H := CFC.sqrt G
  have hh : Hᴴ = H := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
  have h2 : H*H = G := CFC.sqrt_mul_sqrt_self G hg.nonneg
  let R (i : Fin m) : Matrix (Fin m) (Fin m) ℂ := Matrix.single a i 1
  let P (i : Fin m) : Matrix (Fin m) (Fin m) ℂ := Matrix.single i i 1
  let A (i : Fin m) := R i * H
  have hR (i : Fin m) : (R i)ᴴ * R i = P i := by
    simp [R, P, Matrix.single_mul_single_same]
  have hP (i : Fin m) : P i * G * P i = P i := by
    ext j k
    unfold P
    by_cases h : j = i
    · subst j
      by_cases h : k = i
      · subst k
        simp [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, hd]
      · simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, Ne.symm h]
    · simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm h]
  have ha (i : Fin m) : matrixAbs (A i) = H * P i * H := by
    have hg' : (A i)ᴴ * A i = H * P i * H := by
      unfold A
      rw [Matrix.conjTranspose_mul, hh, ← Matrix.mul_assoc, Matrix.mul_assoc H, hR]
    have hs : (H * P i * H).PosSemidef := hg' ▸ Matrix.posSemidef_conjTranspose_mul_self (A i)
    apply posSemidef_eq_of_sq_eq (matrixAbs_posSemidef _) hs
    rw [matrixAbs_mul_self, hg']
    symm
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (H * P i) H H, h2,
      Matrix.mul_assoc H (P i), Matrix.mul_assoc H, hP]
  refine ⟨A, ?_, ?_⟩
  · have hsum : ∑ i, P i = 1 := Matrix.sum_single_one
    simp only [ha, ← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, h2]
  · have hsum : (∑ i, R i)ᴴ * (∑ i, R i) = Matrix.of (fun _ _ => (1:ℂ)) := by
      rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, R, Matrix.conjTranspose_single, star_one,
        Matrix.single_mul_single_same, one_mul]
      exact Matrix.sum_sum_single _
    rw [num, schattenNorm_two_sq]
    unfold A
    rw [← Finset.sum_mul, Matrix.conjTranspose_mul, hh, ← Matrix.mul_assoc, Matrix.mul_assoc H,
      hsum, Matrix.trace_mul_cycle, h2]

private theorem ones_psd (a : Fin m) :
    (Matrix.of (fun _ _ : Fin m => (1:ℂ))).PosSemidef := by
  let R : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i _ => if i = a then 1 else 0
  have he : Rᴴ * R = Matrix.of (fun _ _ => (1:ℂ)) := by
    ext i j
    simp [Matrix.mul_apply, R]
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- An explicit extremizer at exponent two, already in order m. -/
theorem square_example (hm : 1 ≤ m) :
    ∃ A : Tuple m m, 0 < den 2 A ∧
      num 2 A ^ 2 = ((1 + Real.sqrt (m:ℝ)) / 2) * den 2 A ^ 2 := by
  let a : Fin m := ⟨0, hm⟩
  let J := Matrix.of (fun _ _ : Fin m => (1:ℂ))
  let s := Real.sqrt (m:ℝ)
  let t := 1 / (1 + s)
  let G : Matrix (Fin m) (Fin m) ℂ := (1-t) • (1 : Matrix (Fin m) (Fin m) ℂ) + t • J
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : s^2 = (m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+s)).mpr (by linarith)
  have hg : G.PosSemidef :=
    (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht')).add ((ones_psd a).smul ht)
  have hd (i : Fin m) : G i i = 1 := by simp [G, J, Complex.real_smul]
  obtain ⟨A, hA, hn⟩ := gram_example a G hg hd
  have hj : J * J = (m:ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply, Complex.real_smul]
  have htr : G.trace = (m : ℂ) := by simp [Matrix.trace, Matrix.diag, hd]
  have hjt : J.trace = (m : ℂ) := by simp [Matrix.trace, Matrix.diag, J]
  have hprod : (G * J).trace.re = s * m := by
    unfold G
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hj,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, hjt]
    simp [Complex.real_smul]
    unfold t
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * m) hs']
  have hden : den 2 A ^ 2 = (1-t) * m + t * (s*m) := by
    rw [den, hA, schattenNorm_two_sq, hg.isHermitian.eq]
    conv_lhs => arg 1; arg 1; rhs; unfold G
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr]
    simp [Complex.real_smul, hprod]
  refine ⟨A, ?_, ?_⟩
  · refine (den_nonneg _ _).lt_of_ne ?_
    intro h
    have hz : (∑ i, matrixAbs (A i)) = 0 := eq_zero_of_schattenNorm_zero h.symm
    rw [hA] at hz
    have hh := hd a
    simp [hz] at hh
  · change num 2 A ^ 2 = (1+s) / 2 * den 2 A ^ 2
    rw [hn, hden, hprod]
    unfold t
    field_simp
    ring

private theorem lower_two {n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.sqrt ((1 + Real.sqrt (m:ℝ)) / 2) ≤ fixed m n 2 := by
  obtain ⟨A, hd, he⟩ := square_example hm
  have hr : Real.sqrt ((1 + Real.sqrt (m:ℝ)) / 2) = ratio 2 A := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (ratio_nonneg _ _)).mp
    rw [Real.sq_sqrt (by positivity), ratio, div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hd.ne')]
  rw [hr]
  exact (ratio_le_fixed hm (by norm_num) le_rfl A).trans
    (fixed_mono hm (by norm_num) le_rfl hmn)

/-- The exact endpoint over all orders. -/
theorem sharp_two (hm : 1 ≤ m) :
    sharp m 2 = Real.sqrt ((1 + Real.sqrt (m:ℝ)) / 2) := by
  refine le_antisymm (sharp_le (Real.sqrt_nonneg _) (fun A => schattenNorm_two_sum_le hm A)) ?_
  refine (lower_two hm le_rfl).trans ?_
  rw [fixed_eq_sharpThrough _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact sharpThrough_le_sharp hm (by norm_num) le_rfl _

/-- At exponent two the full optimum is already attained once n reaches m. -/
theorem fixed_two {n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    fixed m n 2 = Real.sqrt ((1 + Real.sqrt (m:ℝ)) / 2) := by
  refine le_antisymm ?_ (lower_two hm hmn)
  rw [fixed_eq_sharpThrough _ _ (by norm_num : (2:ℝ) ≠ 0), ← sharp_two hm]
  exact sharpThrough_le_sharp hm (by norm_num) le_rfl _

end Lee

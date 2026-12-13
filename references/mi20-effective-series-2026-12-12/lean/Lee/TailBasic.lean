import Lee.TailDef

/-! Spectral counts and matrix powers. All counts use unnormalized trace. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Block Matrix NLA.MI20 NLA.MI20.Internal
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
  {t u p : ℝ} {n : ℕ}

theorem tail_anti (ha : A.IsHermitian) (htu : t ≤ u) : tail A u ≤ tail A t := by
  rw [tail, tail, spectralSum_eq _ ha, spectralSum_eq _ ha]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | norm_num1; done | linarith

theorem tail_zero_of_bound (ha : A.IsHermitian) (h : ‖A‖ ≤ t) : tail A t = 0 := by
  rw [tail, spectralSum_eq _ ha]
  apply Finset.sum_eq_zero
  intro i _
  let : Nonempty ι := ⟨i⟩
  have he := spectrum.norm_le_norm_of_mem (ha.eigenvalues_mem_spectrum_real i)
  rw [Real.norm_eq_abs] at he
  exact ite_eq_right (not_lt.mpr ((le_abs_self _).trans (he.trans h)))

theorem posTrace_neg_eq (p : ℝ) (A : Matrix ι ι ℂ) :
    posTrace p (-A) = negTrace p A := by
  simp [posTrace, negTrace, spectralSum, roots_charpoly_neg]

theorem posTrace_of_psd {Z : Matrix (Fin n) (Fin n) ℂ} (hz : Z.PosSemidef) (hp : 0 < p) :
    posTrace p Z = schattenNorm p Z ^ p := by
  have hw := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)).isHermitian
  have hw2 := CFC.sqrt_mul_sqrt_self Z hz.nonneg
  have he := Lee.Neutral.row_den hp (CFC.sqrt Z)
  rw [hw.eq, hw2] at he
  rw [← he, posTrace, spectralSum_eq _ hz.isHermitian, spectralSum_eq _ hz.isHermitian]
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (hz.eigenvalues_nonneg i)]

theorem tail_square {Z : Matrix (Fin n) (Fin n) ℂ} (hz : Z.PosSemidef) (ht : 0 ≤ t) :
    tail (Z * Z) (t*t) = tail Z t := by
  have he : Z * Z = spectralFun hz.isHermitian (fun x => (x:ℂ) * x) := by
    rw [← spectralFun_mul, spectralFun_id]
  rw [he, tail, tail, spectralSum_eq _ hz.isHermitian]
  unfold spectralSum spectralFun
  rw [charpoly_unitary_conj, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      Function.comp_def, ← Complex.ofReal_mul, Complex.ofReal_re]
    change (∑ i, if t*t < hz.isHermitian.eigenvalues i * hz.isHermitian.eigenvalues i
      then (1:ℝ) else 0) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [← sq, ← sq]
    simp only [sq_lt_sq₀ ht (hz.eigenvalues_nonneg i)]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

theorem Input.pencil_hermitian (x : Input) (a b : ℝ) : (x.pencil a b).IsHermitian := by
  unfold Input.pencil
  rw [← sq]
  exact (x.hQ.smul (by simp [IsSelfAdjoint])).add
    ((x.hZ.isHermitian.pow 2).smul (by simp [IsSelfAdjoint]))

theorem Input.pencil_le (x : Input) {b c : ℝ} (h : b ≤ c) (a : ℝ) :
    x.pencil a b ≤ x.pencil a c := by
  unfold Input.pencil
  rw [← sq]
  exact add_le_add_right (smul_le_smul_of_nonneg_right h (x.hZ.pow 2).nonneg) _

end Lee.Cert

import Lee.BandALTAnalytic

/-! Spectral identities at the interpolation point and on the two strip boundaries. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert.ALT
open NLA.MI20 NLA.MI20.Internal Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

theorem spec_congr (ha : A.PosSemidef) {f g : ℝ → ℂ} (h : ∀ x, 0 ≤ x → f x = g x) :
    spectralFun ha.isHermitian f = spectralFun ha.isHermitian g := by
  unfold spectralFun
  have he : (fun i => f (ha.isHermitian.eigenvalues i)) =
      (fun i => g (ha.isHermitian.eigenvalues i)) :=
    funext fun i => h _ (ha.eigenvalues_nonneg i)
  rw [he]

theorem pow_eq (ha : A.PosSemidef) (r : ℝ) :
    A ^ r = spectralFun ha.isHermitian (fun x => ((x ^ r : ℝ) : ℂ)) := by
  rw [CFC.rpow_eq_cfc_real ha.nonneg, ha.isHermitian.cfc_eq]
  rfl

theorem pow_add (ha : A.PosSemidef) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    A ^ r * A ^ s = A ^ (r+s) := by
  rw [pow_eq ha, pow_eq ha, pow_eq ha, spectralFun_mul]
  exact spec_congr ha fun x hx => by
    rw [← Complex.ofReal_mul, Real.rpow_add_of_nonneg hx hr.le hs.le]

theorem trace_pow (ha : A.PosSemidef) (s : ℝ) :
    (Matrix.trace (A ^ s)).re = spectralSum (fun x => x ^ s) A := by
  rw [pow_eq ha, trace_spectralFun, Complex.re_sum, spectralSum_eq _ ha.isHermitian]
  simp

theorem Z_add (ha : A.PosSemidef) (z w : ℂ) : Z ha z * Z ha w = Z ha (z+w) := by
  unfold Z
  rw [spectralFun_mul]
  exact spec_congr ha fun x _ => (cpowPos_add x z w).symm

theorem Z_real (ha : A.PosSemidef) {r : ℝ} (hr : 0 < r) : Z ha (r:ℂ) = A ^ r := by
  rw [pow_eq ha]
  refine spec_congr ha (fun x hx => ?_)
  rw [cpowPos_ofReal]
  rcases hx.eq_or_lt with h|h
  · simp [← h, Real.zero_rpow hr.ne']
  · rw [ite_eq_left h]

theorem Z_normal (ha : A.PosSemidef) (z : ℂ) :
    (Z ha z)ᴴ * Z ha z = Z ha z * (Z ha z)ᴴ := by
  unfold Z
  rw [spectralFun_conjTranspose, spectralFun_mul, spectralFun_mul]
  exact spec_congr ha fun _ _ => mul_comm _ _

theorem Z_star (ha : A.PosSemidef) {z : ℂ} (hz : 0 < z.re) :
    Z ha z * (Z ha z)ᴴ = A ^ (z.re + z.re) := by
  unfold Z
  rw [spectralFun_conjTranspose, spectralFun_mul, pow_eq ha]
  refine spec_congr ha fun x hx => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_cpowPos, Real.rpow_add_of_nonneg hx hz.le hz.le]
  rcases hx.eq_or_lt with h|h
  · simp [← h, Real.zero_rpow hz.ne']
  · rw [ite_eq_left h, sq]

theorem Z_contract (ha : A.PosSemidef) {z : ℂ} (hz : z.re = 0) :
    (1 - Z ha z * (Z ha z)ᴴ).PosSemidef := by
  let f (x : ℝ) := 1 - ‖cpowPos x z‖ ^ 2
  have hf (x : ℝ) : 0 ≤ f x := by
    unfold f
    rw [norm_cpowPos, hz, Real.rpow_zero]
    split <;> norm_num
  have hsub : 1 - Z ha z * (Z ha z)ᴴ =
      spectralFun ha.isHermitian (fun x => (f x : ℂ)) := by
    unfold Z
    rw [spectralFun_conjTranspose, spectralFun_mul]
    have hone : (1 : Matrix (Fin n) (Fin n) ℂ) =
        spectralFun ha.isHermitian (fun _ => 1) := by
      unfold spectralFun
      rw [Matrix.diagonal_one, Matrix.mul_one]
      exact (Unitary.coe_mul_star_self _).symm
    rw [hone]
    unfold spectralFun
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    simp only [f, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub, Complex.ofReal_one]
  rw [hsub]
  exact spectralFun_posSemidef ha.isHermitian f fun _ => hf _

theorem hs_contract (Y X : Matrix (Fin n) (Fin n) ℂ) (hx : (1 - X * Xᴴ).PosSemidef) :
    (schattenNorm 2 (Y * X))^2 ≤ (schattenNorm 2 Y)^2 := by
  have h := trace_mul_posSemidef_re_nonneg (Matrix.posSemidef_conjTranspose_mul_self Y) hx
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, ← Matrix.mul_assoc] at h
  rw [Internal.schattenNorm_two_sq, Internal.schattenNorm_two_sq, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ Y X, Matrix.trace_mul_comm]
  exact sub_nonneg.mp h

theorem norm_trace_bound (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ‖Matrix.trace (X * Y)‖ ≤ ((schattenNorm 2 X)^2 + (schattenNorm 2 Y)^2) / 2 := by
  refine (NLA.MI20.norm_trace_mul_le_schattenHolder X Y Real.HolderConjugate.two_two).trans ?_
  nlinarith [sq_nonneg (schattenNorm 2 X - schattenNorm 2 Y)]

end Lee.Cert.ALT

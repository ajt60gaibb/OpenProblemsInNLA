import Lee.Localize
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Spectral coordinates for the localization argument. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert
open Matrix NLA.MI20 Lee.Block
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem band_diag_psd {A D : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (hd : D.PosSemidef) :
    (fromBlocks A (0 : Matrix ι ι ℂ) 0 D).PosSemidef := by
  let I := (1 : Matrix ι ι ℂ)
  let O := (0 : Matrix ι ι ℂ)
  have he := (ha.mul_mul_conjTranspose_same (fromRows I O)).add
    (hd.mul_mul_conjTranspose_same (fromRows O I))
  rw [fromRows_mul I O A, fromRows_mul O I D] at he
  simpa only [I, O, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, fromBlocks_add, conjTranspose_one, conjTranspose_zero,
    Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] using he

/-- The order bounds for one spectral coordinate lift to the doubled matrix. -/
theorem linearize_order {Q Z : Matrix ι ι ℂ} {t : ι → ℝ}
    (h1 : Q ≤ diagonal (fun i => (t i:ℂ))) (h2 : -Q ≤ diagonal (fun i => (t i:ℂ)))
    (h3 : Z ≤ diagonal (fun i => (t i:ℂ))) (hz : Z.PosSemidef) :
    let S := diagonal (fun i : ι ⊕ ι => (2:ℂ) * ((Sum.elim t t i : ℝ) : ℂ))
    linearize Q Z ≤ S ∧ -linearize Q Z ≤ S := by
  let T := diagonal (fun i => (t i:ℂ))
  let I := (1 : Matrix ι ι ℂ)
  let O := (0 : Matrix ι ι ℂ)
  intro S
  have he : S = fromBlocks (T+T) O O (T+T) := by
    have hh : T + T = diagonal (fun i => (2:ℂ) * (t i:ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst j; simp [T, two_mul]
      · simp [T, h]
    rw [hh, show O = (0 : Matrix ι ι ℂ) from rfl, fromBlocks_diagonal]
    funext j
    cases j <;> rfl
  have htz : (T-Z).PosSemidef := Matrix.le_iff.mp h3
  have ht : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hz.nonneg.trans h3)
  have hd : (T + (T-Z)).PosSemidef := ht.add htz
  have h₁ : (fromBlocks Z (-Z) (-Z) Z).PosSemidef := by
    have hh := hz.mul_mul_conjTranspose_same (fromRows I (-I))
    rw [fromRows_mul] at hh
    simpa only [I, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols, conjTranspose_one, conjTranspose_neg, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hh
  have h₂ : (fromBlocks Z Z Z Z).PosSemidef := by
    have hh := hz.mul_mul_conjTranspose_same (fromRows I I)
    rw [fromRows_mul] at hh
    simpa only [I, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hh
  rw [he, Matrix.le_iff, Matrix.le_iff, linearize, hz.isHermitian.eq, sub_neg_eq_add,
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_add]
  constructor
  · have hh := (band_diag_psd ((Matrix.le_iff.mp h1).add htz) hd).add h₁
    rw [fromBlocks_add] at hh
    convert hh using 2 <;> simp only [T] <;> abel
  · have hh := (band_diag_psd ((Matrix.le_iff.mp h2).add htz) hd).add h₂
    rw [fromBlocks_add] at hh
    convert hh using 2 <;> simp only [T] <;> abel

private theorem band_rot_charpoly (U Q : Matrix ι ι ℂ) (hu : U * Uᴴ = 1) :
    (Uᴴ * Q * U).charpoly = Q.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem band_rot_block (U Q Z : Matrix ι ι ℂ) (hu : U * Uᴴ = 1) :
    (linearize (Uᴴ * Q * U) (Uᴴ * Z * U)).charpoly = (linearize Q Z).charpoly := by
  let O := (0 : Matrix ι ι ℂ)
  let V := fromBlocks U O O U
  have hv : V * Vᴴ = 1 := by
    simp [V, O, fromBlocks_conjTranspose, fromBlocks_multiply, hu, fromBlocks_one]
  rw [← band_rot_charpoly V (linearize Q Z) hv]
  simp [V, O, linearize, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_assoc]

/-- Rotate to diagonalize the common scale without changing the trace data. -/
theorem rotate_band {p : ℝ} (hp : 1 < p) (m : ℕ) (x : Input) :
    ∃ (y : Input) (t : Fin y.n → ℝ), (∀ i, 0 ≤ t i) ∧ y.triple m p = x.triple m p ∧
      (∑ i, t i ^ p) = x.budget p ∧ y.Q ≤ diagonal (fun i => (t i:ℂ)) ∧
      -y.Q ≤ diagonal (fun i => (t i:ℂ)) ∧ y.Z ≤ diagonal (fun i => (t i:ℂ)) := by
  let T := matrixAbs x.Q + x.Z
  have ht : T.PosSemidef := (matrixAbs_posSemidef x.Q).add x.hZ
  let t := ht.isHermitian.eigenvalues
  let V := ht.isHermitian.eigenvectorUnitary
  let U := (V : Matrix (Fin x.n) (Fin x.n) ℂ)
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self V
  have hu' : Uᴴ * U = 1 := Unitary.coe_star_mul_self V
  have hd : diagonal (fun i => (t i:ℂ)) = Uᴴ * T * U := by
    have h : T = U * diagonal (fun i => (t i:ℂ)) * Uᴴ := ht.isHermitian.spectral_theorem
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul,
      Matrix.mul_assoc, hu', Matrix.mul_one]
  have hq : (Uᴴ * x.Q * U).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, x.hQ.eq, Matrix.mul_assoc]
  let y : Input := ⟨x.n, Uᴴ*x.Q*U, Uᴴ*x.Z*U, hq, x.hZ.conjTranspose_mul_mul_same U⟩
  have hmono (B : Matrix (Fin x.n) (Fin x.n) ℂ) (hb : B ≤ T) :
      Uᴴ * B * U ≤ diagonal (fun i => (t i:ℂ)) := by
    rw [hd, Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.le_iff.mp hb).conjTranspose_mul_mul_same U
  have hq1 : x.Q ≤ matrixAbs x.Q := Matrix.le_iff.mpr (Internal.matrixAbs_sub_self_posSemidef x.hQ)
  have hq2 : -x.Q ≤ matrixAbs x.Q := by
    rw [Matrix.le_iff, sub_neg_eq_add]
    exact Internal.matrixAbs_add_self_posSemidef x.hQ
  have hT : matrixAbs x.Q ≤ T := le_add_of_nonneg_right x.hZ.nonneg
  refine ⟨y, t, ht.eigenvalues_nonneg, ?_, ?_, hmono x.Q (hq1.trans hT), ?_,
    hmono x.Z (le_add_of_nonneg_left (matrixAbs_posSemidef _).nonneg)⟩
  · have hnorm : schattenNorm p (Uᴴ*x.Z*U) = schattenNorm p x.Z := by
      change schattenNorm p ((star V).val*x.Z*V.val) = _
      rw [Internal.schattenNorm_mul_unitary, Internal.schattenNorm_unitary_mul]
    simp only [y, Input.triple, posTrace, negTrace, spectralSum, hnorm,
      band_rot_charpoly U _ hu, band_rot_block U _ _ hu]
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hs : 0 ≤ ∑ i, t i ^ p := Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (ht.eigenvalues_nonneg i) _
    change (∑ i, t i ^ p) = schattenNorm p T ^ p
    rw [Internal.schattenNorm_posSemidef ht, one_div, Real.rpow_inv_rpow hs hp0.ne']
  · simpa only [y, Matrix.mul_neg, Matrix.neg_mul] using hmono (-x.Q) (hq2.trans hT)

end Lee.Cert

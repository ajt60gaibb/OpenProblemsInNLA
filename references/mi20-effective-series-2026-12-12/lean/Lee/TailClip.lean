import Lee.TailSchur
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Spectral comparison after replacing the quadratic term of a Hermitian
pencil by its positive part. For either sign of the coefficient, the cost
in eigenvalue count is bounded by the original far negative tail. -/

set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

private theorem tail_shift_le (ha : A.IsHermitian) (t : ℝ) :
    tail (A - t • 1) 0 ≤ tail A t := by
  apply tail_compress (ha.sub (isHermitian_one.smul (star_trivial _))) ha 0 t 1
  simp

/-- Subadditivity of positive index, applied after shifting each summand. -/
theorem tail_add_le (ha : A.IsHermitian) (hb : B.IsHermitian) (s t : ℝ) :
    tail (A+B) (s+t) ≤ tail A s + tail B t := by
  let L := A - s • 1
  let R := B - t • 1
  let D := fromBlocks L 0 0 R
  let V := fromRows (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
  have hd : D.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr ⟨ha.sub (isHermitian_one.smul (star_trivial _)),
      conjTranspose_zero, conjTranspose_zero, hb.sub (isHermitian_one.smul (star_trivial _))⟩
  have he : tail D 0 = tail L 0 + tail R 0 := by
    unfold tail spectralSum D
    rw [charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
      (mul_ne_zero (charpoly_monic L).ne_zero (charpoly_monic R).ne_zero),
      Multiset.map_add, Multiset.sum_add]
  apply le_trans (b := tail D 0)
  · apply tail_compress (ha.add hb) hd (s + t) 0 V
    unfold D V L R
    rw [zero_smul, sub_zero, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.mul_assoc, fromBlocks_mul_fromRows, fromCols_mul_fromRows, add_smul]
    simp only [conjTranspose_one, mul_one, one_mul, zero_add, add_zero]
    exact le_of_eq (by abel)
  · rw [he]
    exact add_le_add (tail_shift_le ha _) (tail_shift_le hb _)

private theorem clipped_tail (hb : B.IsHermitian) {u : ℝ} (hu : 0 ≤ u) (b : ℝ) :
    tail (b • cfc (fun x : ℝ => max (-x) 0) B) (|b| *u) ≤ tail (-B) u := by
  rw [← cfc_const_mul b (fun x : ℝ => max (-x) 0) B, tail, tail, spectralSum, hb.charpoly_cfc_eq, Polynomial.roots_prod]
  · have hh : spectralSum (fun x => if u < x then 1 else 0) (-B) =
        spectralSum (fun x => if u < -x then 1 else 0) B := by
      simp [spectralSum, roots_charpoly_neg]
    rw [hh, spectralSum_eq _ hb]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    change (∑ i, if |b| *u < b * max (-hb.eigenvalues i) 0 then (1:ℝ) else 0) ≤ _
    apply Finset.sum_le_sum
    intro i _
    by_cases h : u < -hb.eigenvalues i
    · simp only [ite_eq_left h]
      split <;> norm_num
    have hh' : b * max (-hb.eigenvalues i) 0 ≤ |b| *u :=
      mul_le_mul (le_abs_self b) (max_le (le_of_not_gt h) hu) (le_max_right _ _) (abs_nonneg _)
    simp [h, not_lt.mpr hh']
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

private theorem clipped_decomp (hb : B.IsHermitian) :
    cfc (fun x : ℝ => max x 0) B = B + cfc (fun x : ℝ => max (-x) 0) B := by
  have h : (fun x : ℝ => max x 0) = fun x => id x + max (-x) 0 := by
    funext x
    simp only [id_eq]
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), add_neg_cancel]
  rw [h, cfc_add B id (fun x : ℝ => max (-x) 0), cfc_id ℝ B hb.isSelfAdjoint]

private theorem clipped_norm (B : Matrix ι ι ℂ) :
    ‖cfc (fun x : ℝ => max x 0) B‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty ι with h|h
  · rw [Subsingleton.elim (cfc (fun x : ℝ => max x 0) B) B]
  apply norm_cfc_le (norm_nonneg _)
  intro x hx
  have hs := spectrum.norm_le_norm_of_mem hx
  rw [Real.norm_eq_abs] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans hs) (norm_nonneg _)

/-- The positive part is a square with controlled operator norm, and
clipping introduces at most the specified horizontal and vertical errors. -/
theorem clip {n : ℕ} (Q B : Matrix (Fin n) (Fin n) ℂ) (hq : Q.IsHermitian)
    (hb : B.IsHermitian) {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hbn : ‖B‖ ≤ 4*d^2)
    (hbad : tail (-B) (2*d^2*s^2) ≤ 2*s^2*n) :
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef ∧ ‖Z‖ ≤ 4*d ∧ ∀ a b t : ℝ,
      (tail (a • Q + b • B) (t+2*|b| *d^2*s^2) ≤ tail (a • Q + b • (Z*Z)) t + 2*s^2*n) ∧
      (tail (a • Q + b • (Z*Z)) (t+2*|b| *d^2*s^2) ≤ tail (a • Q + b • B) t + 2*s^2*n) := by
  let P := cfc (fun x : ℝ => max x 0) B
  let D := cfc (fun x : ℝ => max (-x) 0) B
  have hp : 0 ≤ P := cfc_nonneg (fun _ _ => le_max_right _ _)
  have hn : 0 ≤ D := cfc_nonneg (fun _ _ => le_max_right _ _)
  have hf : P = B + D := clipped_decomp hb
  refine ⟨CFC.sqrt P, Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P), ?_, ?_⟩
  · rw [CFC.norm_sqrt P hp]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, (clipped_norm B).trans (hbn.trans (by nlinarith))⟩
  rw [CFC.sqrt_mul_sqrt_self P hp]
  intro a b t
  let u := 2*d^2*s^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hq' := hq.smul (show IsSelfAdjoint a from star_trivial _)
  have hd' := (Matrix.nonneg_iff_posSemidef.mp hn).isHermitian
  have hh : ∀ c : ℝ, tail (c • D) (|c| * u) ≤ 2*s^2*n :=
    fun c => (clipped_tail hb hu c).trans hbad
  rw [show 2*|b| *d^2*s^2 = |b| * u by unfold u; ring]
  constructor
  · have he : a • Q + b • B = (a • Q + b • P) + (-b) • D := by
      rw [hf, smul_add, neg_smul]
      abel
    rw [he, ← abs_neg b]
    exact (tail_add_le (hq'.add ((Matrix.nonneg_iff_posSemidef.mp hp).isHermitian.smul
      (star_trivial _))) (hd'.smul (star_trivial _)) _ _).trans (add_le_add le_rfl (hh (-b)))
  · have he : a • Q + b • P = (a • Q + b • B) + b • D := by
      rw [hf, smul_add, add_assoc]
    rw [he]
    exact (tail_add_le (hq'.add (hb.smul (star_trivial _))) (hd'.smul (star_trivial _)) _ _).trans
      (add_le_add le_rfl (hh b))

end Lee.Cert

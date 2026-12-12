import Lee.Localize
import Mathlib.Tactic.NoncommRing

/-!
Weighted Schur multiplier trace bound.  A diagonal congruence gives
a weighted row estimate at every index, even on the kernel of the scale.
A scalar quadratic bound and summation in both orientations then give
the trace estimate without estimating a multiplier norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.Cert
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B U : Matrix ι ι ℂ} {t : ι → ℝ} {p ε : ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem band_mul_entry (hb : B.IsHermitian) (i j : ι) :
    B i j * B j i = ((‖B i j‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rhs; rw [← hb.apply, Complex.star_def]
  rw [Complex.mul_conj', Complex.ofReal_pow]

private theorem band_row (ht : ∀ i, 0 ≤ t i)
    (h1 : B ≤ diagonal (fun i => (t i:ℂ)))
    (h2 : -B ≤ diagonal (fun i => (t i:ℂ))) (hb : B.IsHermitian) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (∀ i, 0 < t i → d i = (t i)⁻¹) ∧
      ∀ i, ∑ j, d j * ‖B i j‖ ^ 2 ≤ t i := by
  let w : ι → ℝ := fun i => if t i = 0 then 1 else (t i)⁻¹
  let d : ι → ℝ := fun i => w i + w i - w i * t i * w i
  have hd (i : ι) (hi : 0 < t i) : d i = (t i)⁻¹ := by
    simp [d, w, hi.ne']
  refine ⟨d, ?_, hd, ?_⟩
  · intro i
    rcases (ht i).eq_or_lt with h|h
    · simp [d, w, ← h]
    · rw [hd i h]
      exact inv_pos.mpr h
  let T := diagonal fun i => (t i:ℂ)
  let W := diagonal fun i => (w i:ℂ)
  have hw : Wᴴ = W := by
    rw [show W = _ from rfl, diagonal_conjTranspose]
    simp [W, Pi.star_def]
  have hD : W + W - W*T*W = diagonal (fun i => (d i:ℂ)) := by
    unfold W T
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add, diagonal_sub]
    simp [d]
  have h₁ := (Matrix.le_iff.mp h1).conjTranspose_mul_mul_same (1 + W*B)
  have h₂ := (Matrix.le_iff.mp h2).conjTranspose_mul_mul_same (1 - W*B)
  have hh := h₁.add h₂
  change ((1 + W*B)ᴴ * (T-B) * (1+W*B) + (1-W*B)ᴴ * (T - -B) * (1-W*B)).PosSemidef at hh
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hb.eq, hw] at hh
  have eq : (1+B*W) * (T-B) * (1+W*B) + (1-B*W) * (T - -B) * (1-W*B)
      = T - B*(W+W-W*T*W)*B + (T - B*(W+W-W*T*W)*B) := by noncomm_ring
  rw [eq, hD] at hh
  intro i
  have h := (Complex.nonneg_iff.mp (hh.diag_nonneg (i:=i))).1
  have hdiag : (B * diagonal (fun i => (d i:ℂ)) * B) i i =
      ((∑ j, d j * ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, mul_comm (B i j), mul_assoc, band_mul_entry hb, Complex.ofReal_mul]
  simp only [Matrix.add_apply, Matrix.sub_apply, hdiag, T, diagonal_apply_eq, Complex.add_re,
    Complex.sub_re, Complex.ofReal_re] at h
  linarith

private theorem band_scalar {a b d u e : ℝ} (ha : 0 < a) (hd : 0 < d)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hu : 0 ≤ u) (hh : e^2 ≤ ε^2 * a * d) (p : ℝ) :
    2 * (|e| * b * u) ≤ ε * (a^(p-1) * (d*b^2) + a^(2-p) * u^2) := by
  let x := a^(p-1) * (d*b^2)
  let y := a^(2-p) * u^2
  have heq : x*y = a*d*b^2*u^2 := by
    have hh' : a^(p-1)*a^(2-p) = a := by
      rw [← Real.rpow_add ha, show p-1+(2-p)=1 by ring, Real.rpow_one]
    rw [show x*y = a^(p-1)*a^(2-p)*d*b^2*u^2 by unfold x y; ring, hh']
  change 2 * (|e| * b * u) ≤ ε * (x+y)
  have nx : 0 ≤ x := by unfold x; positivity
  have ny : 0 ≤ y := by unfold y; positivity
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  calc
    _ = 4 * (e^2 * (b^2*u^2)) := by rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    _ ≤ 4 * ((ε^2*a*d) * (b^2*u^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by norm_num)
    _ = ε^2 * (4*(x*y)) := by rw [heq]; ring
    _ ≤ ε^2 * (x+y)^2 := mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (x-y)]) (sq_nonneg ε)
    _ = _ := (mul_pow ε (x+y) 2).symm

private theorem band_trace_weight (hu : U.IsHermitian) (w : ι → ℝ) :
    (Matrix.trace ((U * U) * diagonal (fun i => (w i : ℂ)))).re =
      ∑ i, ∑ j, w i * ‖U i j‖^2 := by
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [band_mul_entry hu, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- Entrywise control on the attenuation of a symmetric multiplier implies a
weighted trace bound when the input is dominated on both sides by the diagonal scale. -/
theorem band_schur (hp : 1 < p) (_hp' : p < 2) (he : 0 ≤ ε) (ht : ∀ i, 0 ≤ t i)
    (h1 : B ≤ diagonal (fun i => (t i:ℂ))) (h2 : -B ≤ diagonal (fun i => (t i:ℂ)))
    (hb : B.IsHermitian) (hu : U.IsHermitian) (E : ι → ι → ℝ)
    (hs : ∀ i j, E i j = E j i)
    (hd : ∀ i j, 0 < t j → t j ≤ t i → (E i j)^2 * t j ≤ ε^2 * t i) :
    (Matrix.trace (U * Matrix.of (fun i j => (E i j:ℂ) * B i j))).re ≤
      ε * ((∑ i, t i ^ p) +
        (Matrix.trace ((U * U) * diagonal (fun i => ((t i ^ (2-p) : ℝ) : ℂ)))).re) := by
  obtain ⟨d,hpos,hinv,hrow⟩ := band_row ht h1 h2 hb
  let c := fun i j => t i^(p-1) * (d j * ‖B i j‖^2) + t i^(2-p) * ‖U i j‖^2
  have hc (i j : ι) : 0 ≤ c i j := by
    have ht' := ht i
    have hd' := hpos j
    unfold c
    positivity
  have hzero (i j : ι) (hi : t j = 0) : B i j = 0 := by
    have hj : d i * ‖B j i‖ ^ 2 ≤ 0 := by
      refine le_trans (Finset.single_le_sum (f:=fun k => d k * ‖B j k‖ ^ 2)
        (fun k _ => mul_nonneg (hpos k).le (sq_nonneg _)) (Finset.mem_univ i)) ?_
      exact (hrow j).trans_eq hi
    have hh := nonpos_of_mul_nonpos_right hj (hpos i)
    have hji : B j i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
    rw [← hb.apply i j, hji, star_zero]
  let g := fun i j => |E i j| * ‖B i j‖ * ‖U i j‖
  have hg (i j : ι) (hij : t j ≤ t i) : 2 * g i j ≤ ε * c i j := by
    rcases (ht j).eq_or_lt with h|h
    · have h' : g i j = 0 := by simp [g, hzero i j h.symm]
      rw [h', mul_zero]
      exact mul_nonneg he (hc i j)
    · have hh : (E i j)^2 ≤ ε^2 * t i * d j := by
        rw [hinv j h, ← div_eq_mul_inv, le_div_iff₀ h]
        exact hd i j h hij
      exact band_scalar (h.trans_le hij) (hpos j) he (norm_nonneg _) (norm_nonneg _) hh p
  have hg' (i j : ι) : 2 * g i j ≤ ε * (c i j + c j i) := by
    rcases le_total (t j) (t i) with h|h
    · exact (hg i j h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hc j i)) he)
    · have hsym : g i j = g j i := by
        unfold g
        rw [hs i j, ← hb.apply i j, ← hu.apply i j, norm_star, norm_star]
      rw [hsym]
      exact (hg j i h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hc i j)) he)
  have htr : (Matrix.trace (U * Matrix.of (fun i j => (E i j:ℂ) * B i j))).re ≤
      ∑ i, ∑ j, g i j := by
    rw [Matrix.trace, Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_le_sum
    intro j _
    apply (Complex.re_le_norm _).trans_eq
    rw [Matrix.of_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hs j i, ← hb.apply j i, norm_star]
    exact mul_comm _ _
  have hsum : ∑ i, ∑ j, g i j ≤ ε * (∑ i, ∑ j, c i j) := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => hg' i j
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hh
    rw [show (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j from Finset.sum_comm] at hh
    linarith only [hh]
  refine htr.trans (hsum.trans (mul_le_mul_of_nonneg_left ?_ he))
  rw [band_trace_weight hu (fun i => t i^(2-p)), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold c
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add_left ?_ _
  have hn := Real.rpow_nonneg (ht i) (p-1)
  apply (mul_le_mul_of_nonneg_left (hrow i) hn).trans_eq
  have hh := Real.rpow_add_of_nonneg (ht i) (sub_nonneg.mpr hp.le) (show (0:ℝ) ≤ 1 by norm_num)
  rw [sub_add_cancel, Real.rpow_one] at hh
  exact hh.symm

end Lee.Cert

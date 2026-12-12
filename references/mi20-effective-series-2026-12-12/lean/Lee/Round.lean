import Lee.Rational

/-! Quantitative rounding of complex matrix tuples in the Hilbert–Schmidt norm. -/

set_option autoImplicit false
noncomputable section

namespace Lee
open NLA.MI20
open scoped Matrix ComplexConjugate

variable {m n k : ℕ}

theorem hs_sq_entries (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 A ^ 2 = ∑ j, ∑ i, ‖A i j‖ ^ 2 := by
  rw [schattenNorm_two_sq]
  have h (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, h]

theorem entry_le_hs (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A i j‖ ≤ schattenNorm 2 A := by
  refine le_of_sq_le_sq ?_ (NLA.MI20.Internal.schattenNorm_nonneg _ _)
  rw [hs_sq_entries]
  calc
    ‖A i j‖ ^ 2 ≤ ∑ t, ‖A t j‖ ^ 2 :=
      Finset.single_le_sum (f := fun t => ‖A t j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun t => ∑ s, ‖A s t‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

private theorem round_nonneg (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ a : Fin (k+1), |x - (a.val : ℝ) / k| ≤ 1 / (k:ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : x * (k : ℝ) ≤ k := by simpa using mul_le_mul_of_nonneg_right hx' hk'.le
  refine ⟨⟨⌊x * (k : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le h)⟩, ?_⟩
  rw [sub_div' hk'.ne', abs_div, abs_of_pos hk', abs_of_nonneg
    (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hx hk'.le)))]
  exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (x * (k : ℝ))]) hk'.le

private theorem round_real (hk : 1 ≤ k) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ a : FracCode k, |x - fracValue a| ≤ 1 / (k:ℝ) := by
  have he : k - 1 + 1 = k := Nat.sub_add_cancel hk
  let d : Fin (k+1) := ⟨k-1, by omega⟩
  rcases le_total 0 x with h|h
  · obtain ⟨a, ha⟩ := round_nonneg hk x h (le_trans (le_abs_self x) hx)
    exact ⟨(a,0,d), by simpa [fracValue, d, he] using ha⟩
  · obtain ⟨a, ha⟩ := round_nonneg hk (-x) (neg_nonneg.mpr h) (le_trans (neg_le_abs x) hx)
    refine ⟨(0,a,d), ?_⟩
    rw [← abs_neg] at ha
    simpa [fracValue, d, he, neg_div, sub_eq_add_neg, add_comm] using ha

private theorem round_complex (hk : 1 ≤ k) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ a : FracCode k × FracCode k, ‖z - complexValue a‖ ≤ 2 / (k:ℝ) := by
  obtain ⟨a, ha⟩ := round_real hk z.re ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨b, hb⟩ := round_real hk z.im ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨(a,b), (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  simp only [complexValue, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  exact (add_le_add ha hb).trans_eq (by ring)

/-- Every tuple in the unit Hilbert–Schmidt balls has a nearby rational grid point. -/
theorem round_hs (hk : 1 ≤ k) (A : Tuple m n) (ha : ∀ i, schattenNorm 2 (A i) ≤ 1) :
    ∃ B ∈ grid k m n, ∀ i, schattenNorm 2 (A i - B i) ≤ 2 * (n:ℝ) / k := by
  have h (i : Fin m) (r s : Fin n) :=
    round_complex hk (A i r s) ((entry_le_hs (A i) r s).trans (ha i))
  choose c hc using h
  refine ⟨tupleValue c, tupleValue_mem_grid c, fun i => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hs_sq_entries]
  calc
    _ ≤ ∑ _s : Fin n, ∑ _r : Fin n, ((2:ℝ) / k)^2 := by
      exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hc i r s) _
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Lee

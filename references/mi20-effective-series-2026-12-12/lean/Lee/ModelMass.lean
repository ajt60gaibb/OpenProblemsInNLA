import Lee.Model

/-!
The power sums of the two lists of a pair are precisely the traces of the
positive and negative powers of its difference, with zero terms omitted.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}

private theorem filter_power (hp : 0 < p) (S : Multiset ℝ) :
    mass p (S.filter (0 < ·)) = (S.map fun x => (max x 0) ^ p).sum := by
  unfold mass
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    by_cases h : 0 < a
    · simp [h, max_eq_left h.le, ih]
    · simp [h, max_eq_right (not_lt.mp h), Real.zero_rpow hp.ne', ih]

theorem mass_pos_eq (hp : 0 < p) (Q : Matrix ι ι ℂ) :
    mass p (pos Q) = posTrace p Q := by
  rw [pos, filter_power hp, spec, Multiset.map_map]
  rfl

theorem mass_neg_eq (hp : 0 < p) (Q : Matrix ι ι ℂ) :
    mass p (neg Q) = negTrace p Q := by
  simp only [neg, mass_pos_eq hp, posTrace, negTrace, spectralSum,
    roots_charpoly_neg, Multiset.map_map, Function.comp_def, Complex.neg_re]

private theorem pos_card_le (Q : Matrix ι ι ℂ) : (pos Q).card ≤ Fintype.card ι := by
  refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
  rw [spec, Multiset.card_map]
  simpa only [Matrix.charpoly_natDegree_eq_dim] using Polynomial.card_roots' Q.charpoly

private theorem spectral_nonneg {q : ℝ} (_hq : 0 < q) {Q : Matrix ι ι ℂ} (hq : Q.PosSemidef) :
    0 ≤ spectralSum (fun x => x ^ q) Q := by
  rw [spectralSum_eq _ hq.isHermitian]
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hq.eigenvalues_nonneg i) _

theorem Model.props {p u v : ℝ} {n : ℕ} {P N : Multiset ℝ}
    (h : Model p n P N u v) (hp : 0 < p) :
    Positive P ∧ Positive N ∧ P.card ≤ n ∧ N.card ≤ n ∧ 0 ≤ u ∧ 0 ≤ v := by
  obtain ⟨k,hk,X,Y,hx,hy,rfl,rfl,rfl,rfl⟩ := h
  have hc : Fintype.card (Fin k) ≤ n := by simpa using hk
  exact ⟨fun _ h => (Multiset.mem_filter.mp h).2,
    fun _ h => (Multiset.mem_filter.mp h).2, (pos_card_le _).trans hc,
    (pos_card_le _).trans hc, spectral_nonneg (half_pos hp) (sandwich_psd Y hx), spectral_nonneg hp hy⟩

open Lee.Neutral

/-- Compare two spectra via the positive and negative parts of their disjoint union. -/
private theorem compare_powers {α : Type} [Fintype α] (a b : α → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hp : 1 < p)
    (h : ∀ t : ℝ, 0 ≤ t → (∑ i, max (a i - t) 0) ≤ ∑ i, max (b i - t) 0) :
    (∑ i, (max (a i) 0)^p) ≤ ∑ i, (b i)^p := by
  let c : α ⊕ α → ℝ := Sum.elim (fun i => max (a i) 0) (fun i => -b i)
  have hc : ∀ t : ℝ, 0 ≤ t →
      (∑ i, max (c i - 1*t) 0) ≤ ∑ i, max (-c i - t) 0 := by
    intro t ht
    have h₁ (i : α) : max (max (a i) 0 - t) 0 = max (a i - t) 0 := by
      rcases le_total 0 (a i) with ha|ha
      · rw [max_eq_left ha]
      · rw [max_eq_right ha, max_eq_right (sub_nonpos.mpr ht),
          max_eq_right (sub_nonpos.mpr (ha.trans ht))]
    have h₂ (i : α) : max (-b i - t) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr ((neg_nonpos.mpr (hb i)).trans ht))
    have h₃ (i : α) : max (-max (a i) 0 - t) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr ((neg_nonpos.mpr (le_max_right _ _)).trans ht))
    simpa only [one_mul, Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, neg_neg,
      h₁, h₂, h₃, Finset.sum_const_zero, add_zero, zero_add] using h t ht
  have ha (i : α) : 0 ≤ max (a i) 0 := le_max_right _ _
  simpa only [Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, neg_neg,
    max_eq_left (ha _), max_eq_right (neg_nonpos.mpr (hb _)),
    max_eq_right (neg_nonpos.mpr (ha _)), max_eq_left (hb _),
    Real.zero_rpow (zero_lt_one.trans hp).ne', Finset.sum_const_zero,
    add_zero, zero_add, Real.one_rpow, one_mul] using powers c zero_lt_one hp hc

/-- The negative part of X-Y costs at most the denominator of the pair. -/
theorem Model.mass_le_den {p u v : ℝ} {n : ℕ} {P N : Multiset ℝ}
    (h : Model p n P N u v) (hp : 1 < p) : mass p N ≤ v := by
  obtain ⟨k,_,X,Y,hx,hy,_,rfl,_,rfl⟩ := h
  have hq := hy.isHermitian.sub hx.isHermitian
  rw [neg, neg_sub, mass_pos_eq (zero_lt_one.trans hp), posTrace,
    spectralSum_eq _ hq, spectralSum_eq _ hy.isHermitian]
  refine compare_powers _ _ hy.eigenvalues_nonneg hp ?_
  intro t _
  obtain ⟨V,hv,hv2,hopt⟩ := proj_max (Y-X) hq t
  have hvp : V.PosSemidef := by
    simpa only [hv.eq,hv2] using posSemidef_conjTranspose_mul_self V
  have hxv := NLA.MI20.Internal.trace_mul_posSemidef_re_nonneg hx hvp
  have hle := proj_le (-Y) hy.isHermitian.neg t V hv hv2
  have hs : (∑ i, max (-hy.isHermitian.neg.eigenvalues i - t) 0) =
      ∑ i, max (hy.isHermitian.eigenvalues i - t) 0 := by
    rw [← spectralSum_eq (fun x => max (-x-t) 0) hy.isHermitian.neg,
      ← spectralSum_eq (fun x => max (x-t) 0) hy.isHermitian]
    simp only [spectralSum, roots_charpoly_neg, Multiset.map_map, Function.comp_def,
      Complex.neg_re, neg_neg]
  rw [← hopt, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [hs, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg] at hle
  linarith

end Lee.Pair

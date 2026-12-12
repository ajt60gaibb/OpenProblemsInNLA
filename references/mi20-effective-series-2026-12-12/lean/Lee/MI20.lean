import Lee.Sharp

/-!
The precise domain in the statement of MI-20. The matrix order is positive
and the sum of the matrix absolute values is required to be nonzero.
-/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20
open scoped Matrix ComplexOrder
variable {m n : ℕ} {p : ℝ}

/-- The domain of the original supremum. -/
def mi20Ratios (m : ℕ) (p : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 1 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
    (∑ i, matrixAbs (A i)) ≠ 0 ∧
    r = schattenNorm p (∑ i, A i) / schattenNorm p (∑ i, matrixAbs (A i))}

private theorem zero_norm (hp : 0 < p) :
    schattenNorm p (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  apply schattenNorm_zero_transfer _ (p := 2) _ hp
  have hh := NLA.MI20.schattenNorm_two_sq (0 : Matrix (Fin n) (Fin n) ℂ)
  simpa using hh

/-- Rational counterexamples can always be taken inside the precise domain. -/
theorem smaller_ratio_witness (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2)
    {c : ℝ} (hlt : c < seriesValue m p) :
    ∃ (k n : ℕ) (A : Tuple m n), 1 ≤ n ∧ n ≤ k ∧ A ∈ grid k m n ∧
      (∑ i, matrixAbs (A i)) ≠ 0 ∧ 0 < den p A ∧ c < ratio p A := by
  obtain ⟨k, n, A, hnk, ha, he⟩ := smaller_real_fails hm hp hp' hlt
  have hd : 0 < den p A := by
    refine (den_nonneg p A).lt_of_ne ?_
    intro h
    have hu := sharp_bound_Icc hm hp hp' A
    rw [← h, mul_zero] at hu he
    exact he.not_ge hu
  have hz : (∑ i, matrixAbs (A i)) ≠ 0 := by
    intro hz
    unfold den at hd
    rw [hz, zero_norm (zero_lt_one.trans_le hp)] at hd
    exact hd.false
  have hn : 1 ≤ n := by
    by_contra! h
    have h0 : n = 0 := by omega
    subst n
    exact hz (Subsingleton.elim _ _)
  exact ⟨k, n, A, hn, hnk, ha, hz, hd, (lt_div_iff₀ hd).mpr he⟩

theorem series_isLUB (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    IsLUB (mi20Ratios m p) (seriesValue m p) := by
  constructor
  · rintro _ ⟨_, _, A, _, rfl⟩
    rw [series_eq_sharp hm hp hp']
    exact ratio_le_sharp_Icc hm hp hp' A
  · intro c hc
    by_contra! h
    obtain ⟨_, n, A, hn, _, _, hz, _, hlt⟩ := smaller_ratio_witness hm hp hp' h
    exact hlt.not_ge (hc (show ratio p A ∈ mi20Ratios m p from ⟨n, hn, A, hz, rfl⟩))

/-- The non-effective series identity, specialized to the problem's parameter range. -/
theorem mi20 (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    sSup {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∑ i, matrixAbs (A i)) ≠ 0 ∧
      r = schattenNorm p (∑ i, A i) / schattenNorm p (∑ i, matrixAbs (A i))}
      = approx m p 0 + ∑' j, (approx m p (j+1) - approx m p j) := by
  have hm' : 1 ≤ m := by omega
  obtain ⟨_, n, A, hn, _, _, hz, _, _⟩ := smaller_ratio_witness hm' hp.le hp'.le
    (zero_lt_one.trans_le (one_le_series hm' hp.le hp'.le))
  have hs : (mi20Ratios m p).Nonempty := ⟨ratio p A, n, hn, A, hz, rfl⟩
  exact ((series_isLUB hm' hp.le hp'.le).csSup_eq hs)

end Lee

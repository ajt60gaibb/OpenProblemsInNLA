import Lee.Main

/-!
The unrestricted least real coefficient, with rational counterexamples
for every strictly smaller real number. The order-one example eliminates
any sign condition on proposed coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20 NLA.MI20.Internal
open scoped Matrix ComplexOrder
variable {m : ℕ} {p : ℝ}

/-- The first matrix is the scalar one and the others are zero. -/
theorem unit_example (hm : 1 ≤ m) (p : ℝ) :
    ∃ A : Tuple m 1, A ∈ grid 1 m 1 ∧ 0 < den p A ∧ num p A = den p A := by
  let i₀ : Fin m := ⟨0, hm⟩
  let A : Tuple m 1 := fun i => if i = i₀ then 1 else 0
  have ha (i : Fin m) : matrixAbs (A i) = A i := by
    apply matrixAbs_posSemidef_eq
    unfold A
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  have hsum : ∑ i, A i = 1 := by simp [A]
  have hden : den p A = schattenNorm p (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simp only [den, ha, hsum]
  refine ⟨A, ?_, ?_, by simp only [num, hsum, hden]⟩
  · let code : TupleCode 1 m 1 := fun i _ _ => ((if i = i₀ then 1 else 0, 0, 0), 0, 0, 0)
    have he : tupleValue code = A := by
      funext i
      ext j l
      have hjl : j = l := Subsingleton.elim _ _
      by_cases hi : i = i₀ <;>
        simp [tupleValue, complexValue, fracValue, code, A, hi, hjl]
    rw [← he]
    exact tupleValue_mem_grid code
  · refine (den_nonneg p A).lt_of_ne ?_
    intro h
    rw [hden] at h
    have hz := schattenNorm_zero_transfer _ h.symm (show (0:ℝ) < 2 by norm_num)
    have hh := NLA.MI20.schattenNorm_two_sq (1 : Matrix (Fin 1) (Fin 1) ℂ)
    simp [hz] at hh

theorem one_le_series (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    1 ≤ seriesValue m p := by
  obtain ⟨A, _, hd, he⟩ := unit_example hm p
  rw [series_eq_sharp hm hp hp']
  have hh := ratio_le_sharp_Icc hm hp hp' A
  rwa [ratio, he, div_self hd.ne'] at hh

theorem smaller_real_fails (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2)
    {c : ℝ} (hlt : c < seriesValue m p) :
    ∃ (k n : ℕ) (A : Tuple m n), n ≤ k ∧ A ∈ grid k m n ∧
      c * den p A < num p A := by
  rcases le_or_gt 0 c with hc|hc
  · exact smaller_fails hm hp hp' hc hlt
  obtain ⟨A, ha, hd, he⟩ := unit_example hm p
  exact ⟨1, 1, A, le_rfl, ha, (mul_neg_of_neg_of_pos hc hd).trans (he.symm ▸ hd)⟩

/-- No sign convention on candidate constants, and no dimension bound. -/
theorem series_isLeast_all (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    IsLeast {c : ℝ | ∀ {n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
        schattenNorm p (∑ i, A i) ≤ c * schattenNorm p (∑ i, matrixAbs (A i))}
      (seriesValue m p) := by
  refine ⟨(series_isLeast hm hp hp').1.2, ?_⟩
  intro c hc
  by_contra! h
  obtain ⟨_, _, A, _, _, hA⟩ := smaller_real_fails hm hp hp' h
  exact hA.not_ge (hc A)

end Lee

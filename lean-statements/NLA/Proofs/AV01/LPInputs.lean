import NLA.Proofs.AV01.FeasibilityTests

/-! Explicit rational LP input arrays for each test. Equality is represented
by two inequalities so the arrays fit a standard feasibility interface. -/

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.Proofs.AV01

open NLA.Computation.BinaryEncoding
open NLA.Statements.AV01
open Matrix

private abbrev Row (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin 2

private def rowEquiv (n : ℕ) : Row n ≃ Fin (n + n + 2) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans finSumFinEquiv

/-- `none` denotes the recession check. `some i` denotes the row i face check. -/
private def queryCoefficient (a : AVInput) (test : Option (Fin a.n)) :
    Row a.n → Fin a.n → ℚ
  | .inl (.inl i), j => (a.matrix + 1) i j
  | .inl (.inr i), j => (a.matrix - 1) i j
  | .inr i, j =>
    let row := match test with
      | none => -(∑ k, a.matrix k j)
      | some k => a.matrix k j
    if i = 0 then row else -row

private def queryBound (a : AVInput) (test : Option (Fin a.n)) : Row a.n → ℚ
  | .inl (.inl i) | .inl (.inr i) =>
    match test with
    | none => 0
    | some _ => a.rhs i
  | .inr i =>
    let bound : ℚ := match test with
      | none => 1
      | some k => a.rhs k
    if i = 0 then bound else -bound

def lpMatrix (a : AVInput) (test : Option (Fin a.n)) :
    Matrix (Fin (a.n + a.n + 2)) (Fin a.n) ℚ :=
  Matrix.of fun i j => queryCoefficient a test ((rowEquiv a.n).symm i) j

def lpRhs (a : AVInput) (test : Option (Fin a.n)) : Fin (a.n + a.n + 2) → ℚ :=
  fun i => queryBound a test ((rowEquiv a.n).symm i)

def LPFeasible (a : AVInput) (test : Option (Fin a.n)) : Prop :=
  ∃ x : Fin a.n → ℝ,
    ((lpMatrix a test).map (fun c : ℚ => (c : ℝ))).mulVec x ≤
      fun i => (lpRhs a test i : ℝ)

private theorem lpFeasible_iff_rows (a : AVInput) (test : Option (Fin a.n)) :
    LPFeasible a test ↔ ∃ x : Fin a.n → ℝ, ∀ i : Row a.n,
      (∑ j, (queryCoefficient a test i j : ℝ) * x j) ≤ (queryBound a test i : ℝ) := by
  unfold LPFeasible
  refine exists_congr fun x => ?_
  constructor
  · intro h i
    have hi := h (rowEquiv a.n i)
    simpa [Matrix.mulVec, dotProduct, lpMatrix, lpRhs] using hi
  · intro h i
    simpa [Matrix.mulVec, dotProduct, lpMatrix, lpRhs] using h ((rowEquiv a.n).symm i)

private theorem sum_plus_coefficients (a : AVInput) (i : Fin a.n) (x : Fin a.n → ℝ) :
    (∑ j, (((a.matrix + 1) i j : ℚ) : ℝ) * x j) =
      (realMatrix a).mulVec x i + x i := by
  change ((a.matrix + 1).map (fun c : ℚ => (c : ℝ))).mulVec x i = _
  rw [Matrix.map_add _ Rat.cast_add, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.add_mulVec,
    Matrix.one_mulVec]
  rfl

private theorem sum_minus_coefficients (a : AVInput) (i : Fin a.n) (x : Fin a.n → ℝ) :
    (∑ j, (((a.matrix - 1) i j : ℚ) : ℝ) * x j) =
      (realMatrix a).mulVec x i - x i := by
  change ((a.matrix - 1).map (fun c : ℚ => (c : ℝ))).mulVec x i = _
  rw [Matrix.map_sub _ Rat.cast_sub, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.sub_mulVec,
    Matrix.one_mulVec]
  rfl

private theorem sum_column_sums (a : AVInput) (x : Fin a.n → ℝ) :
    (∑ j, ((∑ k, a.matrix k j : ℚ) : ℝ) * x j) = ∑ k, (realMatrix a).mulVec x k := by
  simp only [Rat.cast_sum, Finset.sum_mul, Matrix.mulVec, dotProduct, realMatrix, Matrix.of_apply]
  exact Finset.sum_comm

private theorem sum_neg_coefficients {n : ℕ} (v x : Fin n → ℝ) :
    (∑ j, -v j * x j) = -(∑ j, v j * x j) := by
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem lpFeasible_recession (a : AVInput) : LPFeasible a none ↔ RecessionFeasible a := by
  rw [lpFeasible_iff_rows]
  refine exists_congr fun x => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · intro h
    have hp (i : Fin a.n) := h (.inl (.inl i))
    have hm (i : Fin a.n) := h (.inl (.inr i))
    have h0 := h (.inr 0)
    have h1 := h (.inr 1)
    simp only [queryCoefficient, queryBound, sum_plus_coefficients, Rat.cast_zero] at hp
    simp only [queryCoefficient, queryBound, sum_minus_coefficients, Rat.cast_zero] at hm
    simp only [queryCoefficient, queryBound, if_true, Rat.cast_neg, sum_neg_coefficients,
      sum_column_sums, Rat.cast_one] at h0
    simp only [queryCoefficient, queryBound, if_neg h10, neg_neg,
      sum_column_sums, Rat.cast_neg, Rat.cast_one] at h1
    exact ⟨fun i => ⟨hp i, hm i⟩, by linarith⟩
  · intro h row
    rcases row with (i | i) | i
    · simpa only [queryCoefficient, queryBound, sum_plus_coefficients, Rat.cast_zero] using (h.1 i).1
    · simpa only [queryCoefficient, queryBound, sum_minus_coefficients, Rat.cast_zero] using (h.1 i).2
    · by_cases hi : i = 0
      · simp only [queryCoefficient, queryBound, if_pos hi, Rat.cast_neg, sum_neg_coefficients,
          sum_column_sums, Rat.cast_one]
        exact h.2.le
      · simp only [queryCoefficient, queryBound, if_neg hi, neg_neg,
          sum_column_sums, Rat.cast_neg, Rat.cast_one]
        linarith [h.2]

theorem lpFeasible_zeroSlack (a : AVInput) (k : Fin a.n) :
    LPFeasible a (some k) ↔ ZeroSlackFeasible a k := by
  rw [lpFeasible_iff_rows]
  refine exists_congr fun x => ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · intro h
    have hp (i : Fin a.n) := h (.inl (.inl i))
    have hm (i : Fin a.n) := h (.inl (.inr i))
    have h0 := h (.inr 0)
    have h1 := h (.inr 1)
    simp only [queryCoefficient, queryBound, sum_plus_coefficients] at hp
    simp only [queryCoefficient, queryBound, sum_minus_coefficients] at hm
    simp only [queryCoefficient, queryBound, if_true] at h0
    simp only [queryCoefficient, queryBound, if_neg h10, Rat.cast_neg, sum_neg_coefficients] at h1
    change (realMatrix a).mulVec x k ≤ realRhs a k at h0
    change -(realMatrix a).mulVec x k ≤ -realRhs a k at h1
    exact ⟨fun i => ⟨hp i, hm i⟩, by linarith⟩
  · intro h row
    rcases row with (i | i) | i
    · simpa only [queryCoefficient, queryBound, sum_plus_coefficients, realRhs] using (h.1 i).1
    · simpa only [queryCoefficient, queryBound, sum_minus_coefficients, realRhs] using (h.1 i).2
    · have hh : (∑ j, (a.matrix k j : ℝ) * x j) = (a.rhs k : ℝ) := h.2
      by_cases hi : i = 0
      · simp only [queryCoefficient, queryBound, if_pos hi, hh, le_refl]
      · simp only [queryCoefficient, queryBound, if_neg hi, Rat.cast_neg, sum_neg_coefficients,
          hh, le_refl]

/-- Exact cardinality is decided by the sign check and infeasibility of each
explicit closed LP, with n variables and n + n + 2 inequality rows. -/
theorem explicit_lp_characterization (a : AVInput) :
    HasExactSolutionCount a ↔ (∀ i, 0 < a.rhs i) ∧ ∀ test, ¬ LPFeasible a test := by
  rw [feasibility_tests_characterization, ← lpFeasible_recession]
  simp only [← lpFeasible_zeroSlack, realRhs, Rat.cast_pos]
  constructor
  · rintro ⟨hb, hr, hf⟩
    refine ⟨hb, ?_⟩
    intro test
    cases test with
    | none => exact hr
    | some i => exact hf i
  · rintro ⟨hb, hf⟩
    exact ⟨hb, hf none, fun i => hf (some i)⟩

/-- A fixed order for calling the recession test and every row test once. -/
def lpTests (a : AVInput) : List (Option (Fin a.n)) :=
  none :: List.ofFn (fun i : Fin a.n => some i)

theorem lpTests_length (a : AVInput) : (lpTests a).length = a.n + 1 := by
  simp [lpTests]

theorem mem_lpTests (a : AVInput) (test : Option (Fin a.n)) : test ∈ lpTests a := by
  cases test <;> simp [lpTests, List.mem_ofFn]

theorem explicit_lp_list_characterization (a : AVInput) :
    HasExactSolutionCount a ↔
      (∀ i, 0 < a.rhs i) ∧ ∀ test ∈ lpTests a, ¬ LPFeasible a test :=
  (explicit_lp_characterization a).trans
    ⟨fun ⟨hb, hc⟩ => ⟨hb, fun test _ => hc test⟩,
      fun ⟨hb, hc⟩ => ⟨hb, fun test => hc test (mem_lpTests a test)⟩⟩

/-- The polynomial dimension term in LP bounds is measured against
the original input word, including its actual rational encodings. -/
theorem av_dimension_le_input_length (a : AVInput) : a.n ≤ (encodeAV a).length := by
  have hRats (qs : List ℚ) : qs.length ≤ (encodeRats qs).length := by
    induction qs with
    | nil => simp [encodeRats]
    | cons q qs ih =>
      have hq : 1 ≤ (encodeRat q).length := by
        simp [encodeRat, encodeInt]
      simp only [encodeRats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have h := hRats (vectorEntries a.rhs)
  simp only [vectorEntries, List.length_ofFn] at h
  change a.n ≤ (encodeRats (vectorEntries a.rhs)).length at h
  rw [encodeAV, List.length_append, List.length_append]
  omega

#assert_trust kernel explicit_lp_characterization
#assert_trust kernel explicit_lp_list_characterization
#print axioms explicit_lp_list_characterization

end NLA.Proofs.AV01

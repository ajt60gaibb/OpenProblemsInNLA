import NLA.AC12.DensePrefix

set_option autoImplicit false

namespace NLA.AC12

/-- A single weighted affine coordinate, with only its selected signs stored. -/
structure DensePrefixTerm where
  weight : ℤ
  constant : ℤ
  coefficients : List (ℕ × ℤ)

private def termForMask (r m : ℕ) (q : ℕ → ℤ) (mask : ℕ) : Option DensePrefixTerm :=
  let missing := r + 1 - mask.bitIndices.length
  if missing ≤ m then
    some ⟨m.choose missing, (missing : ℤ) * q (mask % 2 ^ r),
      mask.bitIndices.map fun i => (i, denseAffineCoefficient r q mask i)⟩
  else none

/-- Precompute affine coordinates for one parent. The list omits all masks
with an infeasible completion size and can be reused by every sign node. -/
def compileDensePrefixTerms (r m : ℕ) (q : ℕ → ℤ) : List DensePrefixTerm :=
  (List.range (2 ^ (r + 1))).filterMap (termForMask r m q)

private def prefixTermStep (fixed row : ℕ) (a : ℤ × ℤ) (p : ℕ × ℤ) : ℤ × ℤ :=
  if fixed.testBit p.1 then (a.1 + p.2 * signAt row p.1, a.2)
  else (a.1, a.2 + |p.2|)

private def evalPrefixTerm (fixed row : ℕ) (t : DensePrefixTerm) : ℤ :=
  let a := t.coefficients.foldl (prefixTermStep fixed row) (t.constant, 0)
  t.weight * (|a.1| + a.2)

/-- Evaluate a precomputed parent at one partial sign assignment. -/
def evalDensePrefixTerms (m : ℕ) (terms : List DensePrefixTerm) (fixed row : ℕ) : ℤ :=
  (m.factorial : ℤ) * (terms.map (evalPrefixTerm fixed row)).sum

private theorem prefixTermFold_eq (fixed row : ℕ) (coefficients : List (ℕ × ℤ)) (p : ℤ × ℤ) :
    coefficients.foldl (prefixTermStep fixed row) p =
      (p.1 + (coefficients.map fun a =>
        if fixed.testBit a.1 then a.2 * signAt row a.1 else 0).sum,
       p.2 + (coefficients.map fun a => if fixed.testBit a.1 then 0 else |a.2|).sum) := by
  induction coefficients generalizing p with
  | nil => simp
  | cons a tail ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    cases h : fixed.testBit a.1 <;> simp [h, prefixTermStep, add_assoc]

private theorem eval_filteredTerms (r m : ℕ) (q : ℕ → ℤ) (fixed row : ℕ) (masks : List ℕ) :
    ((masks.filterMap (termForMask r m q)).map (evalPrefixTerm fixed row)).sum =
      (masks.map fun mask => (m.choose (r + 1 - mask.bitIndices.length) : ℤ) *
        densePartialCoordinate r m q fixed row mask).sum := by
  induction masks with
  | nil => rfl
  | cons mask tail ih =>
    by_cases h : r + 1 - mask.bitIndices.length ≤ m
    · let missing := r + 1 - mask.bitIndices.length
      let t : DensePrefixTerm := ⟨m.choose missing, (missing : ℤ) * q (mask % 2 ^ r),
        mask.bitIndices.map fun i => (i, denseAffineCoefficient r q mask i)⟩
      have ht : termForMask r m q mask = some t := if_pos h
      simp only [List.filterMap_cons_some ht, List.map_cons, List.sum_cons, ih]
      congr 1
      rw [evalPrefixTerm, prefixTermFold_eq, densePartialCoordinate, if_pos h]
      simp [t, missing, List.map_map, Function.comp_def]
    · have hn : termForMask r m q mask = none := if_neg h
      rw [List.filterMap_cons_none hn, List.map_cons, List.sum_cons, ih,
        densePartialCoordinate, if_neg h, mul_zero, zero_add]

/-- Precomputation changes only how the certified prefix bound is evaluated. -/
theorem evalDensePrefixTerms_eq (r m : ℕ) (q : ℕ → ℤ) (fixed row : ℕ) :
    evalDensePrefixTerms m (compileDensePrefixTerms r m q) fixed row =
      densePartialBound r m q fixed row := by
  unfold evalDensePrefixTerms compileDensePrefixTerms densePartialBound
  rw [eval_filteredTerms]

theorem pruningBound_le_evalDensePrefixTerms (r m : ℕ) (q : ℕ → ℤ) (fixed row completed : ℕ)
    (agree : row &&& fixed = completed &&& fixed) :
    pruningBound m (appendProfile m (readDense q) (rowSigns r completed)) ≤
      evalDensePrefixTerms m (compileDensePrefixTerms r m q) fixed row := by
  rw [evalDensePrefixTerms_eq]
  exact pruningBound_le_densePartialBound r m q fixed row completed agree

#assert_trust kernel evalDensePrefixTerms_eq
#assert_trust kernel pruningBound_le_evalDensePrefixTerms

end NLA.AC12

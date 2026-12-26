import NLA.Proofs.AV01.LPInputs

/-! Connecting rational primal and Farkas outputs to the real feasibility
predicates used in the exact AV-01 characterization. -/

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.Proofs.AV01

open NLA.Computation.BinaryEncoding
open Matrix
open scoped Matrix

private def vectorCast {n : ℕ} (x : Fin n → ℚ) : Fin n → ℝ :=
  fun i => (x i : ℝ)

private abbrev matrixCast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℝ := A.map fun c : ℚ => (c : ℝ)

private theorem cast_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℚ) :
    vectorCast (A.mulVec x) = (matrixCast A).mulVec (vectorCast x) := by
  funext i
  simp only [vectorCast, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Matrix.map_apply]

/-- A rational primal output witnesses the real feasibility required by the catalog. -/
theorem lpFeasible_of_rational_primal (a : AVInput) (test : Option (Fin a.n))
    {x : Fin a.n → ℚ} (hx : (lpMatrix a test).mulVec x ≤ lpRhs a test) :
    LPFeasible a test := by
  refine ⟨vectorCast x, ?_⟩
  change (matrixCast (lpMatrix a test)).mulVec (vectorCast x) ≤ vectorCast (lpRhs a test)
  rw [← cast_mulVec]
  exact fun i => Rat.cast_le.mpr (hx i)

/-- A rational Farkas output excludes every real feasible point. The
sparsity certificate of the external solver is unnecessary for this implication. -/
theorem not_lpFeasible_of_rational_farkas (a : AVInput) (test : Option (Fin a.n))
    {y : Fin (a.n + a.n + 2) → ℚ} (hy : 0 ≤ y)
    (hzero : (lpMatrix a test).transpose.mulVec y = 0)
    (hneg : (lpRhs a test) ⬝ᵥ y < 0) : ¬ LPFeasible a test := by
  let A := lpMatrix a test
  let b := lpRhs a test
  intro hx
  obtain ⟨x, hx⟩ := hx
  change (matrixCast A).mulVec x ≤ vectorCast b at hx
  have hyR : 0 ≤ vectorCast y := fun i => Rat.cast_nonneg.mpr (hy i)
  have hzR : (matrixCast A).transpose.mulVec (vectorCast y) = 0 := by
    change (matrixCast A.transpose).mulVec (vectorCast y) = 0
    rw [← cast_mulVec, hzero]
    ext i
    simp [vectorCast]
  have hnR : (vectorCast b) ⬝ᵥ (vectorCast y) < 0 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hneg
    simpa only [vectorCast, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using h
  have hsum : (vectorCast y) ⬝ᵥ (matrixCast A).mulVec x ≤ (vectorCast y) ⬝ᵥ (vectorCast b) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hyR i)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hzR, zero_dotProduct, dotProduct_comm] at hsum
  exact (not_lt_of_ge hsum) hnR

#assert_trust kernel lpFeasible_of_rational_primal
#assert_trust kernel not_lpFeasible_of_rational_farkas
#print axioms lpFeasible_of_rational_primal
#print axioms not_lpFeasible_of_rational_farkas

end NLA.Proofs.AV01

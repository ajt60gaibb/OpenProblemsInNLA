import NLA.Proofs.AV01.CubeDeterminants
import Mathlib.Topology.Instances.Matrix

/-! The compact feasible region and strict slacks in the necessity direction
of Colbrook's characterization. -/

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.Proofs.AV01

open NLA.Computation.BinaryEncoding
open NLA.Statements.AV01
open Matrix

def slack (a : AVInput) (y : Fin a.n → ℝ) : Fin a.n → ℝ :=
  realRhs a - (realMatrix a).mulVec y

def feasibleRegion (a : AVInput) : Set (Fin a.n → ℝ) :=
  {y | ∀ i, |y i| ≤ slack a y i}

def signCube (n : ℕ) : Set (Fin n → ℝ) :=
  {d | InCube d}

theorem isCompact_signCube (n : ℕ) : IsCompact (signCube n) :=
  isCompact_pi_infinite (fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))

theorem slack_eq_of_signed_equation {a : AVInput} {d u : Fin a.n → ℝ}
    (h : (signedMatrix a d).mulVec u = realRhs a) : slack a (signedVector d u) = u := by
  rw [signedMatrix_mulVec] at h
  unfold slack
  rw [← h]
  abel

theorem signedVector_mem_region {a : AVInput} {d u : Fin a.n → ℝ}
    (hd : InCube d) (hu : ∀ i, 0 ≤ u i)
    (h : (signedMatrix a d).mulVec u = realRhs a) : signedVector d u ∈ feasibleRegion a := by
  intro i
  rw [slack_eq_of_signed_equation h, signedVector_apply, abs_mul, abs_of_nonneg (hu i)]
  exact mul_le_of_le_one_left (hu i) (abs_le.mpr (hd i))

theorem exists_signed_representation {a : AVInput} {y : Fin a.n → ℝ} (hy : y ∈ feasibleRegion a) :
    ∃ d : Fin a.n → ℝ, InCube d ∧
      signedVector d (slack a y) = y ∧
      (signedMatrix a d).mulVec (slack a y) = realRhs a := by
  let u := slack a y
  let d (i : Fin a.n) := y i / u i
  have hnonneg (i : Fin a.n) : 0 ≤ u i := (abs_nonneg _).trans (hy i)
  have hd : InCube d := by
    intro i
    apply abs_le.mp
    by_cases hi : u i = 0
    · simp [d, hi]
    · have hpos := lt_of_le_of_ne (hnonneg i) (Ne.symm hi : 0 ≠ u i)
      rw [show d i = y i / u i by rfl, abs_div, abs_of_nonneg (hnonneg i)]
      exact (div_le_one hpos).mpr (hy i)
  have hdu : signedVector d u = y := by
    funext i
    rw [signedVector_apply]
    by_cases hi : u i = 0
    · have hyi : y i = 0 := abs_eq_zero.mp (le_antisymm ((hy i).trans hi.le) (abs_nonneg _))
      simp [hi, hyi]
    · exact div_mul_cancel₀ _ hi
  refine ⟨d, hd, hdu, ?_⟩
  change (signedMatrix a d).mulVec u = realRhs a
  rw [signedMatrix_mulVec, hdu]
  exact sub_add_cancel _ _

noncomputable def cramerSolution (a : AVInput) (d : Fin a.n → ℝ) : Fin a.n → ℝ :=
  (signedMatrix a d).det⁻¹ • (signedMatrix a d).cramer (realRhs a)

theorem cramerSolution_apply (a : AVInput) (d : Fin a.n → ℝ) (i : Fin a.n) :
    cramerSolution a d i = cramerNumerator a d i / (signedMatrix a d).det := by
  rw [cramerSolution, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, cramerNumerator,
    div_eq_mul_inv, mul_comm]

theorem cramerSolution_solves {a : AVInput} {d : Fin a.n → ℝ}
    (hdet : (signedMatrix a d).det ≠ 0) :
    (signedMatrix a d).mulVec (cramerSolution a d) = realRhs a := by
  rw [cramerSolution, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]

theorem eq_cramerSolution {a : AVInput} {d u : Fin a.n → ℝ} (hdet : (signedMatrix a d).det ≠ 0)
    (hu : (signedMatrix a d).mulVec u = realRhs a) : u = cramerSolution a d := by
  have hinj : Function.Injective (signedMatrix a d).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  exact hinj (hu.trans (cramerSolution_solves hdet).symm)

theorem continuous_signedVector {n : ℕ} :
    Continuous (fun x : (Fin n → ℝ) × (Fin n → ℝ) => signedVector x.1 x.2) := by
  apply continuous_pi
  intro i
  simp only [signedVector_apply]
  fun_prop

theorem continuous_slack (a : AVInput) : Continuous (slack a) := by
  apply continuous_pi
  intro i
  simp only [slack, Pi.sub_apply, Matrix.mulVec, dotProduct]
  fun_prop

theorem continuous_det_signedMatrix (a : AVInput) :
    Continuous (fun d => (signedMatrix a d).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [signedMatrix, Matrix.add_apply, Matrix.mul_diagonal]
  fun_prop

theorem continuous_cramerNumerator (a : AVInput) (i : Fin a.n) :
    Continuous (fun d => cramerNumerator a d i) := by
  unfold cramerNumerator
  apply Continuous.matrix_det
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  by_cases hk : k = i
  · simp only [Matrix.updateCol_apply, hk, if_true]
    exact continuous_const
  · simp only [Matrix.updateCol_apply, hk, if_false, signedMatrix, Matrix.add_apply, Matrix.mul_diagonal]
    fun_prop

theorem continuousAt_cramerSolution {a : AVInput} {d : Fin a.n → ℝ}
    (hdet : (signedMatrix a d).det ≠ 0) : ContinuousAt (cramerSolution a) d := by
  rw [continuousAt_pi]
  intro i
  simp only [cramerSolution_apply]
  exact (continuous_cramerNumerator a i).continuousAt.div
    (continuous_det_signedMatrix a).continuousAt hdet

theorem isSolution_iff_abs_eq_slack {a : AVInput} {y : Fin a.n → ℝ} :
    IsSolution a y ↔ ∀ i, |y i| = slack a y i := by
  constructor
  · intro h i
    have hi := h i
    simp only [slack, Pi.sub_apply, realRhs, realMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
    linarith
  · intro h i
    have hi := h i
    simp only [slack, Pi.sub_apply, realRhs, realMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
    linarith

set_option maxHeartbeats 800000 in
/-- Maximum finite cardinality forces a positive right hand side and a
compact feasible region with strict slacks. -/
theorem feasible_characterization_forward {a : AVInput} (h : HasExactSolutionCount a) :
    (∀ i, 0 < realRhs a i) ∧ IsCompact (feasibleRegion a) ∧
      (∀ y ∈ feasibleRegion a, ∀ i, 0 < slack a y i) := by
  have hdet (d : Fin a.n → ℝ) (hd : InCube d) :
      (signedMatrix a d).det ≠ 0 := (positive_signed_determinants h hd).1.ne'
  have hpositive (d : Fin a.n → ℝ) (hd : InCube d) (i : Fin a.n) :
      0 < cramerSolution a d i := by
    rw [cramerSolution_apply]
    obtain ⟨hden, hnum⟩ := positive_signed_determinants h hd
    exact div_pos (hnum i) hden
  have hzero : InCube (0 : Fin a.n → ℝ) := by
    intro i
    norm_num
  have hz (i : Fin a.n) : 0 < realRhs a i := by
    have he : cramerSolution a 0 = realRhs a := by
      simpa [signedMatrix] using cramerSolution_solves (hdet 0 hzero)
    rw [← he]
    exact hpositive 0 hzero i
  let f (d : Fin a.n → ℝ) := signedVector d (cramerSolution a d)
  have hf : f '' signCube a.n = feasibleRegion a := by
    ext y
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact signedVector_mem_region hd (fun i => (hpositive d hd i).le) (cramerSolution_solves (hdet d hd))
    · intro hy
      obtain ⟨d, hd, hdu, hu⟩ := exists_signed_representation hy
      refine ⟨d, hd, ?_⟩
      change signedVector d (cramerSolution a d) = y
      rwa [← eq_cramerSolution (hdet d hd) hu]
  refine ⟨hz, ?_, ?_⟩
  · rw [← hf]
    apply (isCompact_signCube a.n).image_of_continuousOn
    intro d hd
    apply ContinuousAt.continuousWithinAt
    exact continuous_signedVector.continuousAt.comp
      (continuousAt_id.prodMk (continuousAt_cramerSolution (hdet d hd)))
  · intro y hy i
    obtain ⟨d, hd, _, hu⟩ := exists_signed_representation hy
    rw [eq_cramerSolution (hdet d hd) hu]
    exact hpositive d hd i

#assert_trust kernel feasible_characterization_forward
#print axioms feasible_characterization_forward

end NLA.Proofs.AV01

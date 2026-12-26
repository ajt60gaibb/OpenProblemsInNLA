import NLA.Proofs.AV01.SignedSystems
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Colbrook's determinant interpolation on the sign cube.
Both the denominator and Cramer numerators stay positive over the whole cube. -/

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.Proofs.AV01

open NLA.Computation.BinaryEncoding
open NLA.Statements.AV01
open Matrix

def InCube {n : ℕ} (d : Fin n → ℝ) : Prop :=
  ∀ i, -1 ≤ d i ∧ d i ≤ 1

private def AffineInEachCoordinate {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ d i t, f (Function.update d i ((1 - t) * (-1) + t)) =
    (1 - t) * f (Function.update d i (-1)) + t * f (Function.update d i 1)

private theorem positive_of_positive_vertices {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : AffineInEachCoordinate f) (hvertices : ∀ s : SignPattern n, 0 < f (signValue s))
    {d : Fin n → ℝ} (hd : InCube d) : 0 < f d := by
  classical
  have aux (I : Finset (Fin n)) :
      ∀ g : Fin n → ℝ, InCube g → (∀ j ∉ I, g j = -1 ∨ g j = 1) → 0 < f g := by
    induction I using Finset.induction_on with
    | empty =>
      intro g _ hg
      let s (i : Fin n) := decide (g i = 1)
      have hs : signValue s = g := by
        funext i
        rcases hg i (by simp) with h | h <;> norm_num [s, signValue, h]
      rw [← hs]
      exact hvertices s
    | @insert i I hi ih =>
      intro g hg hboundary
      have hup (a : ℝ) (ha : a = -1 ∨ a = 1) : 0 < f (Function.update g i a) := by
        apply ih
        · intro j
          by_cases hji : j = i
          · subst j
            rcases ha with rfl | rfl <;> norm_num
          · simpa [Function.update_of_ne hji] using hg j
        · intro j hj
          by_cases hji : j = i
          · subst j
            simpa using ha
          · simpa [Function.update_of_ne hji] using
              hboundary j (by simp [hji, hj])
      let t : ℝ := (g i + 1) / 2
      have ht : 0 ≤ t := by dsimp [t]; linarith [(hg i).1]
      have ht' : t ≤ 1 := by dsimp [t]; linarith [(hg i).2]
      have eq : (1 - t) * (-1) + t = g i := by dsimp [t]; ring
      have he := hf g i t
      rw [eq, Function.update_eq_self] at he
      rw [he]
      have hneg := hup (-1) (Or.inl rfl)
      have hpos := hup 1 (Or.inr rfl)
      rcases eq_or_lt_of_le ht' with hone | htlt
      · rw [hone]
        simpa using hpos
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr htlt) hneg) (mul_nonneg ht hpos.le)
  exact aux Finset.univ d hd (by simp)

private def signedColumn (a : AVInput) (i : Fin a.n) (b : ℝ) (j : Fin a.n) : ℝ :=
  (1 : Matrix (Fin a.n) (Fin a.n) ℝ) j i + realMatrix a j i * b

private theorem signedMatrix_update (a : AVInput) (d : Fin a.n → ℝ) (i : Fin a.n) (b : ℝ) :
    signedMatrix a (Function.update d i b) = (signedMatrix a d).updateCol i (signedColumn a i b) := by
  ext j k
  by_cases hk : k = i
  · subst k
    simp [signedMatrix, signedColumn, Matrix.mul_diagonal]
  · simp [signedMatrix, Matrix.mul_diagonal, hk]

private theorem signedColumn_interp (a : AVInput) (i : Fin a.n) (t : ℝ) :
    signedColumn a i ((1 - t) * (-1) + t) =
      (1 - t) • signedColumn a i (-1) + t • signedColumn a i 1 := by
  funext j
  simp only [signedColumn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem signedMatrix_det_affine (a : AVInput) :
    AffineInEachCoordinate (fun d => (signedMatrix a d).det) := by
  intro d i t
  simp only [signedMatrix_update, signedColumn_interp, Matrix.det_updateCol_add,
    Matrix.det_updateCol_smul]

def cramerNumerator (a : AVInput) (d : Fin a.n → ℝ) (i : Fin a.n) : ℝ :=
  ((signedMatrix a d).updateCol i (realRhs a)).det

private theorem cramer_update_same (a : AVInput) (d : Fin a.n → ℝ) (i : Fin a.n) (b : ℝ) :
    cramerNumerator a (Function.update d i b) i = cramerNumerator a d i := by
  unfold cramerNumerator
  congr 1
  rw [signedMatrix_update]
  ext j k
  by_cases hk : k = i <;> simp [hk]

private theorem update_cramerCol_commute (a : AVInput) (d : Fin a.n → ℝ) {i j : Fin a.n}
    (hij : i ≠ j) (b : ℝ) :
    (signedMatrix a (Function.update d i b)).updateCol j (realRhs a) =
      ((signedMatrix a d).updateCol j (realRhs a)).updateCol i (signedColumn a i b) := by
  rw [signedMatrix_update]
  ext r k
  by_cases hi : k = i
  · subst k
    simp [hij]
  · simp [Matrix.updateCol_apply, hi]

private theorem cramerNumerator_affine (a : AVInput) (j : Fin a.n) :
    AffineInEachCoordinate (fun d => cramerNumerator a d j) := by
  intro d i t
  by_cases hij : i = j
  · subst j
    simp only [cramer_update_same]
    ring
  · simp only [cramerNumerator, update_cramerCol_commute a d hij, signedColumn_interp,
      Matrix.det_updateCol_add, Matrix.det_updateCol_smul]

theorem cramerNumerator_eq {a : AVInput} {d u : Fin a.n → ℝ}
    (hdet : (signedMatrix a d).det ≠ 0)
    (hu : (signedMatrix a d).mulVec u = realRhs a) (i : Fin a.n) :
    cramerNumerator a d i = (signedMatrix a d).det * u i := by
  let M := signedMatrix a d
  have hinj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hc : M.mulVec (M.cramer (realRhs a)) = M.mulVec (M.det • u) := by
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hu]
  simpa only [M, Matrix.cramer_apply, cramerNumerator, Pi.smul_apply, smul_eq_mul] using
    congrFun (hinj hc) i

private theorem signValue_update (n : ℕ) (s : SignPattern n) (i : Fin n) (b : Bool) :
    signValue (Function.update s i b) =
      Function.update (signValue s) i (if b then 1 else -1) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [signValue]
  · simp [signValue, Function.update_of_ne hji]

private theorem property_constant_of_updates {n : ℕ} (P : SignPattern n → Prop)
    (h : ∀ s i b, P (Function.update s i b) ↔ P s) (s t : SignPattern n) : P t ↔ P s := by
  classical
  let atIndices (F : Finset (Fin n)) (j : Fin n) := if j ∈ F then t j else s j
  have hs : atIndices ∅ = s := by funext j; simp [atIndices]
  have ht : atIndices Finset.univ = t := by funext j; simp [atIndices]
  have aux (F : Finset (Fin n)) : P (atIndices F) ↔ P s := by
    induction F using Finset.induction_on with
    | empty => simp only [hs]
    | @insert i F hi ih =>
      have hu : atIndices (insert i F) = Function.update (atIndices F) i (t i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [atIndices]
        · simp [atIndices, hji]
      rw [hu, h]
      exact ih
  rw [← ht]
  exact aux Finset.univ

/-- The signed determinant and every Cramer numerator are strictly positive
on the full real cube, even when the input has no regularity promise. -/
theorem positive_signed_determinants {a : AVInput} (h : HasExactSolutionCount a)
    {d : Fin a.n → ℝ} (hd : InCube d) :
    0 < (signedMatrix a d).det ∧ ∀ i, 0 < cramerNumerator a d i := by
  classical
  obtain ⟨hstrict, horthants⟩ := orthant_criterion_forward h
  have hsign (s : SignPattern a.n) (i : Fin a.n) :
      0 < cramerNumerator a (signValue s) i ↔ 0 < (signedMatrix a (signValue s)).det := by
    obtain ⟨x, hx, _⟩ := horthants s
    rw [cramerNumerator_eq (signedMatrix_det_ne_zero h s) (abs_solves_signed_matrix hx.1 hx.2)]
    exact mul_pos_iff_of_pos_right (abs_pos.mpr (hstrict x hx.1 i))
  let P (s : SignPattern a.n) := 0 < (signedMatrix a (signValue s)).det
  have hp (s : SignPattern a.n) (i : Fin a.n) (b : Bool) : P (Function.update s i b) ↔ P s := by
    change (0 < (signedMatrix a (signValue (Function.update s i b))).det) ↔
      0 < (signedMatrix a (signValue s)).det
    rw [← hsign (Function.update s i b) i, ← hsign s i, signValue_update, cramer_update_same]
  let s₀ : SignPattern a.n := fun _ => true
  have hs₀ : P s₀ := by
    by_contra hn
    have hneg (s : SignPattern a.n) : 0 < -(signedMatrix a (signValue s)).det := by
      have hns := mt (property_constant_of_updates P hp s₀ s).mp hn
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hns) (signedMatrix_det_ne_zero h s))
    have ha : AffineInEachCoordinate (fun g => -(signedMatrix a g).det) := by
      intro g i t
      linear_combination -(signedMatrix_det_affine a g i t)
    have hzero : InCube (0 : Fin a.n → ℝ) := by intro i; norm_num
    have hbad := positive_of_positive_vertices ha hneg hzero
    norm_num [signedMatrix] at hbad
  have hpositive (s : SignPattern a.n) : P s :=
    (property_constant_of_updates P hp s₀ s).mpr hs₀
  exact ⟨positive_of_positive_vertices (signedMatrix_det_affine a) hpositive hd,
    fun i => positive_of_positive_vertices (cramerNumerator_affine a i)
      (fun s => (hsign s i).mpr (hpositive s)) hd⟩

#assert_trust kernel positive_signed_determinants
#print axioms positive_signed_determinants

end NLA.Proofs.AV01

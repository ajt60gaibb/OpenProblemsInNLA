import NLA.Proofs.AV01.Orthants
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Orthant uniqueness forces nonsingular signed systems, without an input
regularity assumption. The perturbation argument is that of Colbrook, §2. -/

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.Proofs.AV01

open Matrix
open NLA.Computation.BinaryEncoding
open NLA.Statements.AV01

def realMatrix (a : AVInput) : Matrix (Fin a.n) (Fin a.n) ℝ :=
  Matrix.of fun i j => (a.matrix i j : ℝ)

def realRhs (a : AVInput) : Fin a.n → ℝ :=
  fun i => (a.rhs i : ℝ)

def signedVector {n : ℕ} (d u : Fin n → ℝ) : Fin n → ℝ :=
  (Matrix.diagonal d).mulVec u

theorem signedVector_apply {n : ℕ} (d u : Fin n → ℝ) (i : Fin n) :
    signedVector d u i = d i * u i :=
  Matrix.mulVec_diagonal d u i

def signedMatrix (a : AVInput) (d : Fin a.n → ℝ) : Matrix (Fin a.n) (Fin a.n) ℝ :=
  1 + realMatrix a * Matrix.diagonal d

theorem signedMatrix_mulVec (a : AVInput) (d u : Fin a.n → ℝ) :
    (signedMatrix a d).mulVec u = u + (realMatrix a).mulVec (signedVector d u) := by
  rw [signedMatrix, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rfl

theorem signedVector_abs {n : ℕ} {s : SignPattern n} {x : Fin n → ℝ}
    (hx : InOrthant s x) : signedVector (signValue s) (fun i => |x i|) = x := by
  funext i
  rw [signedVector_apply, abs_eq_sign_mul hx]
  cases hs : s i <;> simp [signValue, hs]

theorem signedVector_in_orthant {n : ℕ} (s : SignPattern n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) : InOrthant s (signedVector (signValue s) u) := by
  intro i
  rw [signedVector_apply]
  cases hs : s i <;> simp [signValue, hs, hu i]

theorem abs_signedVector {n : ℕ} (s : SignPattern n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (i : Fin n) :
    |signedVector (signValue s) u i| = u i := by
  rw [signedVector_apply, abs_mul]
  cases hs : s i <;> simp [signValue, hs, abs_of_nonneg (hu i)]

theorem orthant_of_nonnegative_signed_solution {a : AVInput} (s : SignPattern a.n)
    {u : Fin a.n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hb : (signedMatrix a (signValue s)).mulVec u = realRhs a) :
    IsSolution a (signedVector (signValue s) u) := by
  intro i
  have hi := congrFun hb i
  rw [signedMatrix_mulVec] at hi
  rw [abs_signedVector s hu i]
  simpa [realMatrix, realRhs, Matrix.mulVec, dotProduct, add_comm] using hi

theorem abs_solves_signed_matrix {a : AVInput} {s : SignPattern a.n}
    {x : Fin a.n → ℝ} (hx : IsSolution a x) (hxs : InOrthant s x) :
    (signedMatrix a (signValue s)).mulVec (fun i => |x i|) = realRhs a := by
  rw [signedMatrix_mulVec, signedVector_abs hxs]
  funext i
  simpa [realMatrix, realRhs, Matrix.mulVec, dotProduct, add_comm] using hx i

private theorem exists_positive_step {n : ℕ} (u v : Fin n → ℝ) (hu : ∀ i, 0 < u i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 < u i + t * v i := by
  classical
  by_cases h : Nonempty (Fin n)
  · let bound (i : Fin n) := u i / (|v i| + 1)
    let bounds := Finset.univ.image bound
    have hbounds : bounds.Nonempty := Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr h)
    let t := bounds.min' hbounds
    have ht : 0 < t := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem bounds hbounds)
      rw [← show bound i = t from hi]
      exact div_pos (hu i) (by positivity)
    refine ⟨t, ht, fun i => ?_⟩
    have ht_bound : t ≤ bound i :=
      Finset.min'_le bounds (bound i) (Finset.mem_image_of_mem bound (Finset.mem_univ i))
    have hmul : t * (|v i| + 1) ≤ u i := (le_div_iff₀ (by positivity)).mp ht_bound
    have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (v i)) ht.le
    linarith
  · refine ⟨1, zero_lt_one, fun i => ?_⟩
    exact (h ⟨i⟩).elim

/-- With the maximum finite solution count, every signed coefficient
matrix (I+A D_s) is nonsingular. -/
theorem signedMatrix_det_ne_zero {a : AVInput} (h : HasExactSolutionCount a)
    (s : SignPattern a.n) : (signedMatrix a (signValue s)).det ≠ 0 := by
  classical
  obtain ⟨hstrict, horthants⟩ := orthant_criterion_forward h
  obtain ⟨x, hx, huniq⟩ := horthants s
  let u (i : Fin a.n) := |x i|
  have hu (i : Fin a.n) : 0 < u i := abs_pos.mpr (hstrict x hx.1 i)
  have hub := abs_solves_signed_matrix hx.1 hx.2
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  by_contra hvne
  let z : Fin a.n → ℝ := v - w
  have hz : (signedMatrix a (signValue s)).mulVec z = 0 := by
    change (signedMatrix a (signValue s)).mulVec (v - w) = 0
    rw [Matrix.mulVec_sub, hvw, sub_self]
  obtain ⟨t, ht, htpos⟩ := exists_positive_step u z hu
  let u' : Fin a.n → ℝ := u + t • z
  have hu' (i : Fin a.n) : 0 ≤ u' i := (htpos i).le
  have hu'b : (signedMatrix a (signValue s)).mulVec u' = realRhs a := by
    change (signedMatrix a (signValue s)).mulVec (u + t • z) = realRhs a
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz, smul_zero, add_zero]
    exact hub
  have hxx := huniq _ ⟨orthant_of_nonnegative_signed_solution s hu' hu'b,
    signedVector_in_orthant s hu'⟩
  have huu' : u' = u := by
    funext i
    change u' i = |x i|
    rw [← abs_signedVector s hu' i, hxx]
  apply hvne
  funext i
  have hi : u i + t * (v i - w i) = u i := congrFun huu' i
  have hm : t * (v i - w i) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ht.ne')

#assert_trust kernel signedMatrix_det_ne_zero
#print axioms signedMatrix_det_ne_zero

end NLA.Proofs.AV01

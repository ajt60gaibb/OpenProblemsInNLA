import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic

/-! Finite-dimensional complex Schur triangularization in an orthonormal basis. -/

open Module Matrix InnerProductSpace
open scoped ComplexOrder InnerProductSpace Matrix

namespace NLA.Proofs.SP13

universe u

theorem exists_orthonormal_triangular_family (n : ℕ) {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hn : finrank ℂ V = n) (A : V →ₗ[ℂ] V) :
    ∃ v : Fin n → V, Orthonormal ℂ v ∧ ∀ i j, j < i → ⟪v i, A (v j)⟫_ℂ = 0 := by
  induction n generalizing V with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun i => i.elim0⟩
    rw [orthonormal_iff_ite]
    exact fun i => i.elim0
  | succ n ih =>
    have : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℂ V)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    let e := ((↑‖w‖ : ℂ)⁻¹) • w
    have heNorm : ‖e‖ = 1 := by
      have h := norm_ne_zero_iff.mpr (Module.End.hasEigenvector_iff.mp hw).2
      simp [e, norm_smul, norm_inv, Complex.norm_real, inv_mul_cancel₀ h]
    have heNe : e ≠ 0 := by
      intro he
      simp [he] at heNorm
    have heEig : A e = μ • e := by
      simp only [e, map_smul, hw.apply_eq_smul, smul_smul]
      rw [mul_comm μ]
    let W := (ℂ ∙ e)ᗮ
    let _ : Fact (finrank ℂ V = n + 1) := ⟨hn⟩
    let _ := FiniteDimensional.complete ℂ V
    have hW : finrank ℂ W = n := Submodule.finrank_orthogonal_span_singleton heNe
    let T : W →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap.comp (A.comp W.subtype)
    obtain ⟨v, hv, htri⟩ := ih hW T
    refine ⟨Fin.cons e (fun j => (v j : V)), ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          simp [Fin.cons_zero, heNorm, inner_self_eq_norm_sq_to_K]
        | succ j =>
          have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
          simpa only [Fin.cons_zero, Fin.cons_succ, hne,
            if_false] using (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v j).2)
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simpa using (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (v i).2)
        | succ j =>
          simp only [Fin.cons_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp hv i j
    · intro i j hij
      cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [Fin.cons_zero, Fin.cons_succ, heEig, inner_smul_right,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp (v i).2, mul_zero]
        | succ j =>
          simpa only [Fin.cons_succ, T, LinearMap.comp_apply,
            Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
            Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
            (htri i j (Fin.succ_lt_succ_iff.mp hij))

theorem exists_unitary_schur_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      (star (U : Matrix (Fin n) (Fin n) ℂ) * A * U).IsUpperTriangular := by
  obtain ⟨v, hv, htri⟩ := exists_orthonormal_triangular_family n (by simp)
    (Matrix.toEuclideanLin A)
  let U₀ : Matrix (Fin n) (Fin n) ℂ := fun i j => (v j).ofLp i
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    ext i j
    change star (WithLp.ofLp (v i)) ⬝ᵥ WithLp.ofLp (v j) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, orthonormal_iff_ite.mp hv,
      Matrix.one_apply]
  let U : Matrix.unitaryGroup (Fin n) ℂ := ⟨U₀, hU₀, mul_eq_one_comm.mp hU₀⟩
  refine ⟨U, ?_⟩
  intro i j hij
  have hmul : ((U₀ᴴ * A) * U₀) i j = ⟪v i, Matrix.toEuclideanLin A (v j)⟫_ℂ := by
    rw [Matrix.mul_assoc, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, dotProduct_comm]
    rfl
  exact hmul.trans (htri i j hij)

/-- The diagonal of any unitary Schur form lists the characteristic roots
with their algebraic multiplicities. -/
theorem roots_eq_schur_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (htri : (star (U : Matrix (Fin n) (Fin n) ℂ) * A * U).IsUpperTriangular) :
    A.charpoly.roots = Multiset.map
      (fun i : Fin n => (star (U : Matrix (Fin n) (Fin n) ℂ) * A * U) i i) Finset.univ.val := by
  let T : Matrix (Fin n) (Fin n) ℂ := star (U : Matrix (Fin n) (Fin n) ℂ) * A * U
  have hT : T.charpoly = A.charpoly := by
    change ((star (U : Matrix (Fin n) (Fin n) ℂ) * A) * (U : Matrix (Fin n) (Fin n) ℂ)).charpoly = _
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.mul_star_self_of_mem U.property
    rw [hU, Matrix.one_mul]
  change A.charpoly.roots = Multiset.map (fun i : Fin n => T i i) Finset.univ.val
  rw [← hT, Matrix.charpoly_of_isUpperTriangular T htri, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]


#print axioms roots_eq_schur_diagonal
#print axioms exists_unitary_schur_form

end NLA.Proofs.SP13

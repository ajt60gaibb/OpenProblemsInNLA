import NLA.Proofs.SP13.TriangularConjugate
import NLA.Statements.SP13
import NLA.MI20.Proof

/-! Positive semidefinite splittings of the Hermitian parts,
with total trace controlled by the exact sum of singular values. -/

open Matrix
open scoped BigOperators ComplexOrder Matrix

namespace NLA.Proofs.SP13

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem sum_sqrt_symmetric_eigenvalues_eq_eigenvalues₀
    {B : Mat} (hB : B.IsHermitian)
    (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (hT : T.IsSymmetric) (hEq : T = Matrix.toEuclideanLin B)
    {d : ℕ} (hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = d) :
    (∑ j : Fin d, Real.sqrt (hT.eigenvalues hd j)) =
      ∑ j : Fin (Fintype.card (Fin n)), Real.sqrt (hB.eigenvalues₀ j) := by
  subst T
  have he : d = Fintype.card (Fin n) := hd.symm.trans finrank_euclideanSpace
  cases he
  rfl

theorem nuclearNorm_eq_trace_matrixAbs (A : Mat) :
    NLA.Statements.SP13.NuclearNorm A = (NLA.MI20.matrixAbs A).trace.re := by
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  rw [NLA.MI20.matrixAbs, NLA.MI20.Internal.trace_spectralFun, Complex.re_sum]
  simp only [Complex.ofReal_re, NLA.Statements.SP13.NuclearNorm,
    (Matrix.toEuclideanLin A).singularValues_fin hn]
  have hA : (Matrix.toEuclideanLin A).adjoint ∘ₗ Matrix.toEuclideanLin A =
      Matrix.toEuclideanLin (Aᴴ * A) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (Matrix.toLpLin_mul 2 2 2 Aᴴ A).symm
  rw [sum_sqrt_symmetric_eigenvalues_eq_eigenvalues₀
    (Matrix.isHermitian_conjTranspose_mul_self A) _ _ hA hn]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  apply Finset.sum_equiv e (fun _ => by simp)
  intro i _
  change Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ i) =
    Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ (e.symm (e i)))
  rw [e.symm_apply_apply]

private noncomputable def polarSplitPart (U S : Mat) : Mat :=
  (1 / 4 : ℝ) • (U * S * Uᴴ)

private theorem polarSplitPart_psd (U : Mat) {S : Mat} (hS : S.PosSemidef) :
    (polarSplitPart U S).PosSemidef := by
  exact (hS.mul_mul_conjTranspose_same U).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)

private theorem polarSplitPart_sub (U S : Mat) (hS : S.IsHermitian) :
    polarSplitPart (1 + U) S - polarSplitPart (1 - U) S = hermitianRealPart (U * S) := by
  unfold polarSplitPart hermitianRealPart
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, hS]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul]
  push_cast
  ring

private theorem polarSplitPart_sum_trace (U : Matrix.unitaryGroup (Fin n) ℂ) (S : Mat) :
    (polarSplitPart (1 + (U : Mat)) S + polarSplitPart (1 - (U : Mat)) S).trace =
      S.trace := by
  let V : Mat := U
  have hV : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem U.property
  have hTrace : (V * S * Vᴴ).trace = S.trace := by
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  change (polarSplitPart (1 + V) S + polarSplitPart (1 - V) S).trace = _
  unfold polarSplitPart
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    hTrace]
  module

/-- The two positive parts can be chosen with sum of traces exactly the nuclear norm. -/
theorem exists_psd_split_hermitianRealPart (A : Mat) :
    ∃ P Q : Mat, P.PosSemidef ∧ Q.PosSemidef ∧
      hermitianRealPart A = P - Q ∧ P.trace.re + Q.trace.re =
        NLA.Statements.SP13.NuclearNorm A := by
  obtain ⟨U, hU⟩ := NLA.MI20.Internal.exists_unitary_mul_matrixAbs A
  let S := NLA.MI20.matrixAbs A
  have hS : S.PosSemidef := NLA.MI20.Internal.matrixAbs_posSemidef A
  refine ⟨polarSplitPart (1 + (U : Mat)) S, polarSplitPart (1 - (U : Mat)) S,
    polarSplitPart_psd _ hS, polarSplitPart_psd _ hS, ?_, ?_⟩
  · exact (congrArg hermitianRealPart hU).trans (polarSplitPart_sub _ _ hS.isHermitian).symm
  · rw [← Complex.add_re, ← Matrix.trace_add, polarSplitPart_sum_trace,
      nuclearNorm_eq_trace_matrixAbs]

/-- The same trace-cost splitting holds for the imaginary Hermitian part. -/
theorem exists_psd_split_hermitianImagPart (A : Mat) :
    ∃ P Q : Mat, P.PosSemidef ∧ Q.PosSemidef ∧
      hermitianImagPart A = P - Q ∧ P.trace.re + Q.trace.re =
        NLA.Statements.SP13.NuclearNorm A := by
  have hI : hermitianRealPart ((-Complex.I) • A) = hermitianImagPart A := by
    unfold hermitianRealPart hermitianImagPart
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hGram : (((-Complex.I) • A) : Mat)ᴴ * ((-Complex.I) • A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hNorm : NLA.Statements.SP13.NuclearNorm ((-Complex.I) • A) =
      NLA.Statements.SP13.NuclearNorm A := by
    have hSpectral (B C : Mat) (hB : B.IsHermitian) (hC : C.IsHermitian) (h : B = C) :
        NLA.MI20.spectralFun hB (fun x => (Real.sqrt x : ℂ)) =
          NLA.MI20.spectralFun hC (fun x => (Real.sqrt x : ℂ)) := by
      subst C
      rfl
    simp only [nuclearNorm_eq_trace_matrixAbs, NLA.MI20.matrixAbs]
    rw [hSpectral _ _ _ _ hGram]
  simpa only [hI, hNorm] using exists_psd_split_hermitianRealPart ((-Complex.I) • A)

#print axioms nuclearNorm_eq_trace_matrixAbs
#print axioms exists_psd_split_hermitianRealPart
#print axioms exists_psd_split_hermitianImagPart

end NLA.Proofs.SP13

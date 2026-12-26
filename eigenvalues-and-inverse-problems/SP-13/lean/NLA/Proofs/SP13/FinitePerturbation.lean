import NLA.Proofs.SP13.PerturbationParts

/-! Counting estimates for the real parts of the perturbed eigenvalues. -/

open Matrix Module
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace NLA.Proofs.SP13

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Euc" => EuclideanSpace ℂ (Fin n)

private theorem realQuadratic_add (A B : Mat) (x : Euc) :
    realQuadratic (A + B) x = realQuadratic A x + realQuadratic B x := by
  simp [realQuadratic, inner_add_right, Complex.add_re]

private theorem realQuadratic_sub (A B : Mat) (x : Euc) :
    realQuadratic (A - B) x = realQuadratic A x - realQuadratic B x := by
  simp [realQuadratic, inner_sub_right, Complex.sub_re]

private noncomputable def exceptionalIndices {A : Mat} (hA : A.IsHermitian) (t : ℝ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => t < |hA.eigenvalues i|)

private noncomputable def boundedSubspace {A : Mat} (hA : A.IsHermitian) (t : ℝ) :
    Submodule ℂ Euc :=
  vanishingCoordinates hA.eigenvectorBasis (exceptionalIndices hA t)

private theorem realQuadratic_abs_le_on_boundedSubspace {A : Mat} (hA : A.IsHermitian)
    {t : ℝ} {x : Euc} (hx : x ∈ boundedSubspace hA t) :
    |realQuadratic A x| ≤ t * ‖x‖ ^ 2 := by
  rw [realQuadratic_eq_sum hA, ← sum_eigenvectorBasis_sq hA, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : t < |hA.eigenvalues i|
  · have hzero := (mem_vanishingCoordinates_iff _ _ _).mp hx i (by simp [exceptionalIndices, hi])
    simp [hzero]
  · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖hA.eigenvectorBasis.repr x i‖)]
    exact mul_le_mul_of_nonneg_right (not_lt.mp hi) (sq_nonneg _)

private theorem codim_boundedSubspace_le {A : Mat} (hA : A.IsHermitian) (t : ℝ) :
    n - finrank ℂ (boundedSubspace hA t) ≤ (exceptionalIndices hA t).card := by
  have h := dimension_le_card_add_finrank_vanishingCoordinates hA.eigenvectorBasis
    (exceptionalIndices hA t)
  change n ≤ _ + finrank ℂ (boundedSubspace hA t) at h
  omega

private theorem codim_inf_le (U V : Submodule ℂ Euc) :
    n - finrank ℂ ↥(U ⊓ V) ≤ (n - finrank ℂ U) + (n - finrank ℂ V) := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hu := U.finrank_le
  have hv := V.finrank_le
  have huv := (U ⊔ V).finrank_le
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hu hv huv
  omega

private theorem count_psd_le_trace {A : Mat} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ((exceptionalIndices hA.isHermitian t).card : ℝ) ≤ t⁻¹ * A.trace.re := by
  classical
  let s := exceptionalIndices hA.isHermitian t
  have ht' : (s.card : ℝ) * t ≤ A.trace.re := calc
    (s.card : ℝ) * t = ∑ _i ∈ s, t := by simp
    _ ≤ ∑ i ∈ s, hA.isHermitian.eigenvalues i := by
      apply Finset.sum_le_sum
      intro i hi
      have h : t < |hA.isHermitian.eigenvalues i| := by simpa [s, exceptionalIndices] using hi
      simpa only [abs_of_nonneg (hA.eigenvalues_nonneg i)] using h.le
    _ ≤ ∑ i, hA.isHermitian.eigenvalues i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
        hA.eigenvalues_nonneg i)
    _ = A.trace.re := by simp [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ ht).mpr ht'

private theorem count_triangularConjugate_le_trace {A : Mat} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    ((exceptionalIndices (isHermitian_triangularConjugate hA.isHermitian) t).card : ℝ) ≤
      (2 * t⁻¹ * A.trace.re) / Real.log 2 := by
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
    (triangular_exceptional_count_le_trace hA (isHermitian_triangularConjugate hA.isHermitian)
      (triangularConjugate_upper A) (triangularConjugate_apply_diag A) ht)

/-- A subspace of codimension controlled by the trace cost gives a
two-sided quadratic comparison between the real Schur diagonal and the
unitarily conjugated Hermitian input. -/
theorem schur_good_subspace (U : Matrix.unitaryGroup (Fin n) ℂ) (H E : Mat)
    (hH : H.IsHermitian) {T : Mat} (hT : T = (U : Mat)ᴴ * (H + E) * (U : Mat))
    (htri : T.IsUpperTriangular) {t : ℝ} (ht : 0 < t) :
    ∃ W : Submodule ℂ Euc,
      ((n - finrank ℂ W : ℕ) : ℝ) ≤
        (1 + 2 / Real.log 2) * t⁻¹ * NLA.Statements.SP13.NuclearNorm E ∧
      (∀ x ∈ W,
        |realQuadratic (realDiagonal T) x - realQuadratic ((U : Mat)ᴴ * H * (U : Mat)) x| ≤
          (4 * t) * ‖x‖ ^ 2) ∧
      (∑ i, |(T i i).im|) ≤ NLA.Statements.SP13.NuclearNorm E := by
  obtain ⟨P, Q, R, S, hP, hQ, hR, hS, heq, hpq, hrs, him⟩ :=
    schur_difference_and_imaginary_bound U H E hH hT htri
  let WP := boundedSubspace hP.isHermitian t
  let WQ := boundedSubspace hQ.isHermitian t
  let WR := boundedSubspace (isHermitian_triangularConjugate hR.isHermitian) t
  let WS := boundedSubspace (isHermitian_triangularConjugate hS.isHermitian) t
  let W := (WP ⊓ WQ) ⊓ (WR ⊓ WS)
  refine ⟨W, ?_, ?_, him⟩
  · have hP' := (Nat.cast_le (α := ℝ)).mpr (codim_boundedSubspace_le hP.isHermitian t)
    have hQ' := (Nat.cast_le (α := ℝ)).mpr (codim_boundedSubspace_le hQ.isHermitian t)
    have hR' := (Nat.cast_le (α := ℝ)).mpr
      (codim_boundedSubspace_le (isHermitian_triangularConjugate hR.isHermitian) t)
    have hS' := (Nat.cast_le (α := ℝ)).mpr
      (codim_boundedSubspace_le (isHermitian_triangularConjugate hS.isHermitian) t)
    have hz := (Nat.cast_le (α := ℝ)).mpr (codim_inf_le (WP ⊓ WQ) (WR ⊓ WS))
    have hzw := (Nat.cast_le (α := ℝ)).mpr (codim_inf_le WP WQ)
    have hzw' := (Nat.cast_le (α := ℝ)).mpr (codim_inf_le WR WS)
    push_cast at hz hzw hzw'
    have h₁ := hP'.trans (count_psd_le_trace hP ht)
    have h₂ := hQ'.trans (count_psd_le_trace hQ ht)
    have h₃ := hR'.trans (count_triangularConjugate_le_trace hR ht)
    have h₄ := hS'.trans (count_triangularConjugate_le_trace hS ht)
    have htrace :
        t⁻¹ * P.trace.re + t⁻¹ * Q.trace.re +
          (2 * t⁻¹ * R.trace.re) / Real.log 2 +
          (2 * t⁻¹ * S.trace.re) / Real.log 2 =
        (1 + 2 / Real.log 2) * t⁻¹ * NLA.Statements.SP13.NuclearNorm E := by
      linear_combination t⁻¹ * hpq + (2 * t⁻¹ / Real.log 2) * hrs
    rw [← htrace]
    change ((n - finrank ℂ ↥((WP ⊓ WQ) ⊓ (WR ⊓ WS)) : ℕ) : ℝ) ≤ _
    have h₁' : ((n - finrank ℂ WP : ℕ) : ℝ) ≤ _ := h₁
    have h₂' : ((n - finrank ℂ WQ : ℕ) : ℝ) ≤ _ := h₂
    have h₃' : ((n - finrank ℂ WR : ℕ) : ℝ) ≤ _ := h₃
    have h₄' : ((n - finrank ℂ WS : ℕ) : ℝ) ≤ _ := h₄
    linarith only [h₁', h₂', h₃', h₄', hz, hzw, hzw']
  · intro x hx
    have hp := realQuadratic_abs_le_on_boundedSubspace hP.isHermitian hx.1.1
    have hq := realQuadratic_abs_le_on_boundedSubspace hQ.isHermitian hx.1.2
    have hr := realQuadratic_abs_le_on_boundedSubspace
      (isHermitian_triangularConjugate hR.isHermitian) hx.2.1
    have hs := realQuadratic_abs_le_on_boundedSubspace
      (isHermitian_triangularConjugate hS.isHermitian) hx.2.2
    rw [← realQuadratic_sub, heq, realQuadratic_add, realQuadratic_sub, realQuadratic_sub]
    calc
      _ ≤ |realQuadratic P x - realQuadratic Q x| +
          |realQuadratic (triangularConjugate R) x - realQuadratic (triangularConjugate S) x| :=
        abs_add_le _ _
      _ ≤ (|realQuadratic P x| + |realQuadratic Q x|) +
          (|realQuadratic (triangularConjugate R) x| + |realQuadratic (triangularConjugate S) x|) :=
        add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ _ := by linarith only [hp, hq, hr, hs]

#print axioms schur_good_subspace

end NLA.Proofs.SP13

/-
Copyright (c) 2026 Marcio Diaz (Space AI). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcio Diaz (Space AI)

Modified 2026-12-12 for Lean 4.36.0 and Mathlib v4.36.0.
Updated proof tactics and recursion depth. The theorem statements are unchanged.

Open Problem MI-20: Complete finite-matrix Mathlib proofs of polar decomposition,
Schatten Hölder, endpoint `p = 1` and sharp `p = 2` bounds (in `m`, `n`, and `min m n`),
Hadamard Three-Lines log-convexity, finite-matrix interpolation bounds for `p ∈ (1, 2)`,
and the self-adjoint barrier for `p ≥ 1`.

Attribution: The finite-matrix complex-interpolation convexity in `1/p` and the
resulting bounds `((1 + √(min m n)) / 2)^(1 - 1/p)` and `((1 + √m) / 2)^(1 - 1/p)`
were proved earlier in the Evidence Press candidate manuscript *Sharp constants for
sums of matrix moduli when 1 < p < 2: The square case, an interpolation bound for
Lee's problem, and certified failure of rank-one extremisers* (Version 0.1.0-candidate,
15 November 2026, DOI 10.5281/zenodo.24237738, Theorem 2.3, Corollary 2.4, Section 7;
citing Lin–Zhang, Tang–Zhang, and Zhang for the `p = 2` endpoint constants).
-/
import NLA.MI20.Definitions
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option maxRecDepth 8192

open scoped BigOperators Matrix ComplexOrder
open Matrix Complex

namespace NLA.MI20.Internal

open NLA.MI20

/-! ### Section 1: Spectral Functional Calculus, Matrix Modulus, and Schatten Norms -/

section SpectralCalculus

variable {n : ℕ}

lemma spectralFun_id {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    spectralFun hH (fun x => (x : ℂ)) = H := by
  unfold spectralFun
  have hspec := hH.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec.symm

lemma spectralFun_mul {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (f g : ℝ → ℂ) :
    spectralFun hH f * spectralFun hH g = spectralFun hH (fun x => f x * g x) := by
  unfold spectralFun
  set U : Matrix (Fin n) (Fin n) ℂ := ↑hH.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  calc (U * diagonal (fun i => f (hH.eigenvalues i)) * star U) *
        (U * diagonal (fun i => g (hH.eigenvalues i)) * star U)
      = U * diagonal (fun i => f (hH.eigenvalues i)) * (star U * U) *
        diagonal (fun i => g (hH.eigenvalues i)) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => f (hH.eigenvalues i)) *
        diagonal (fun i => g (hH.eigenvalues i))) * star U := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => f (hH.eigenvalues i) * g (hH.eigenvalues i)) * star U := by
          rw [Matrix.diagonal_mul_diagonal]

lemma spectralFun_conjTranspose {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) :
    (spectralFun hH f)ᴴ = spectralFun hH (fun x => star (f x)) := by
  unfold spectralFun
  simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Pi.star_def, Matrix.mul_assoc]

lemma spectralFun_isHermitian_ofReal {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) : (spectralFun hH (fun x => (f x : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, spectralFun_conjTranspose]
  congr 1

lemma spectralFun_posSemidef {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hH.eigenvalues i)) :
    (spectralFun hH (fun x => (f x : ℂ))).PosSemidef := by
  unfold spectralFun
  have hdiag : (Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hf i
  simpa [Matrix.star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

lemma trace_spectralFun {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) :
    Matrix.trace (spectralFun hH f) = ∑ i : Fin n, f (hH.eigenvalues i) := by
  unfold spectralFun
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]

lemma spectralFun_mem_unitary {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ)
    (hf : ∀ i, star (f (hH.eigenvalues i)) * f (hH.eigenvalues i) = 1) :
    spectralFun hH f ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h1 : star (spectralFun hH f) * spectralFun hH f =
      spectralFun hH (fun x => star (f x) * f x) := by
    rw [Matrix.star_eq_conjTranspose, spectralFun_conjTranspose, spectralFun_mul]
  rw [h1]
  unfold spectralFun
  have hdiag : Matrix.diagonal (fun i => star (f (hH.eigenvalues i)) * f (hH.eigenvalues i)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using hf i
    · simp [hij]
  rw [hdiag, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hH.eigenvectorUnitary

lemma spectralFun_mulVec_eigenvectorBasis {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℂ) (j : Fin n) :
    spectralFun hH f *ᵥ ⇑(hH.eigenvectorBasis j) =
      f (hH.eigenvalues j) • ⇑(hH.eigenvectorBasis j) := by
  unfold spectralFun
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hH.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single, mul_one,
    Matrix.mulVec_single, hH.eigenvectorUnitary_col_eq, op_smul_eq_smul]


lemma singularValue_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    0 ≤ singularValue A i := Real.sqrt_nonneg _

lemma singularValue_sq (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (singularValue A i) ^ 2 = (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i :=
  Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)


lemma matrixAbs_isHermitian (A : Matrix (Fin n) (Fin n) ℂ) : (matrixAbs A).IsHermitian :=
  spectralFun_isHermitian_ofReal _ _

lemma matrixAbs_posSemidef (A : Matrix (Fin n) (Fin n) ℂ) : (matrixAbs A).PosSemidef :=
  spectralFun_posSemidef _ _ (fun _ => Real.sqrt_nonneg _)

lemma matrixAbs_mul_self (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixAbs A * matrixAbs A = Aᴴ * A := by
  unfold matrixAbs
  rw [spectralFun_mul]
  have h : spectralFun (Matrix.isHermitian_conjTranspose_mul_self A)
      (fun x => (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ)) =
      spectralFun (Matrix.isHermitian_conjTranspose_mul_self A) (fun x => (x : ℂ)) := by
    unfold spectralFun
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      norm_cast
      exact Real.mul_self_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)
    · simp [hij]
  rw [h, spectralFun_id]

lemma trace_matrixAbs (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (matrixAbs A) = ∑ i : Fin n, (singularValue A i : ℂ) := by
  unfold matrixAbs singularValue
  exact trace_spectralFun _ _


lemma schattenNorm_nonneg (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ schattenNorm p A := by
  unfold schattenNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (singularValue_nonneg A i) p) _

lemma schattenNorm_one (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 1 A = ∑ i : Fin n, singularValue A i := by
  unfold schattenNorm
  simp [Real.rpow_one]

lemma schattenNorm_two_sq (A : Matrix (Fin n) (Fin n) ℂ) :
    (schattenNorm 2 A) ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  unfold schattenNorm
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (singularValue A i) ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (singularValue_nonneg A i) 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg]
  norm_num
  have htr : Matrix.trace (Aᴴ * A) =
      ∑ i : Fin n, ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i : ℂ) := by
    conv_lhs => rw [← spectralFun_id (Matrix.isHermitian_conjTranspose_mul_self A)]
    exact trace_spectralFun _ _
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, ← singularValue_sq A i]

/-- For a positive semidefinite matrix `P`, its trace equals `∑ i, eigenvalues i`. -/
lemma trace_posSemidef_re {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) :
    (Matrix.trace P).re = ∑ i : Fin n, hP.isHermitian.eigenvalues i := by
  conv_lhs => rw [← spectralFun_id hP.isHermitian, trace_spectralFun]
  simp

/-- Uniqueness of PSD square root: if `P.PosSemidef` and `Q.PosSemidef` satisfy `P * P = Q * Q`,
then `P = Q`. -/
lemma posSemidef_eq_of_sq_eq {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hsq : P * P = Q * Q) : P = Q := by
  -- Prove `(P - Q) *ᵥ v = 0` for every eigenvector `v` of `Q`? Better:
  -- For any eigenvector `v` of `P` with eigenvalue `λ ≥ 0`, `Q^2 v = P^2 v = λ^2 v`.
  -- Expand `v` in eigenbasis of `Q`: `∑_j (μ_j^2 - λ^2)^2 |c_j|^2 = 0`, so `μ_j = λ` whenever `c_j ≠ 0`,
  -- hence `Q v = λ v = P v`!
  apply Matrix.toEuclideanLin.injective
  apply (hP.isHermitian.eigenvectorBasis.toBasis).ext
  intro i
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
  set v : EuclideanSpace ℂ (Fin n) := hP.isHermitian.eigenvectorBasis i
  set lam : ℝ := hP.isHermitian.eigenvalues i
  have hlam : 0 ≤ lam := hP.eigenvalues_nonneg i
  have hPv : P *ᵥ ⇑v = lam • ⇑v := hP.isHermitian.mulVec_eigenvectorBasis i
  have hQ2v : (Q * Q) *ᵥ ⇑v = (lam ^ 2) • ⇑v := by
    rw [← hsq, ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_smul, hPv, smul_smul]
    congr 1; ring
  -- Expand `v` in `hQ.isHermitian.eigenvectorBasis`
  have hv_exp : v = ∑ j : Fin n,
      (inner ℂ (hQ.isHermitian.eigenvectorBasis j) v) • hQ.isHermitian.eigenvectorBasis j :=
    (hQ.isHermitian.eigenvectorBasis.sum_repr' v).symm
  -- Show for each `j`, `hQ.isHermitian.eigenvalues j ≠ lam → inner ... = 0`
  have hcoeff : ∀ j : Fin n,
      (hQ.isHermitian.eigenvalues j - lam) •
        (inner ℂ (hQ.isHermitian.eigenvectorBasis j) v) = 0 := by
    intro j
    set w := hQ.isHermitian.eigenvectorBasis j
    set mu := hQ.isHermitian.eigenvalues j
    have hmu : 0 ≤ mu := hQ.eigenvalues_nonneg j
    have hQw : Q *ᵥ ⇑w = mu • ⇑w := hQ.isHermitian.mulVec_eigenvectorBasis j
    have hQ2w : (Q * Q) *ᵥ ⇑w = (mu ^ 2) • ⇑w := by
      rw [← Matrix.mulVec_mulVec, hQw, Matrix.mulVec_smul, hQw, smul_smul]
      congr 1; ring
    have hQ2herm : (Q * Q).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hQ.isHermitian.eq]
    have hinner1 : inner ℂ w (WithLp.toLp 2 ((Q * Q) *ᵥ ⇑v)) =
        ((lam ^ 2 : ℝ) : ℂ) * inner ℂ w v := by
      rw [hQ2v]
      change inner ℂ w ((lam ^ 2 : ℝ) • v) = _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
      rfl
    have hinner2 : inner ℂ w (WithLp.toLp 2 ((Q * Q) *ᵥ ⇑v)) =
        ((mu ^ 2 : ℝ) : ℂ) * inner ℂ w v := by
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ2herm) w v
      change inner ℂ w (Matrix.toLpLin 2 2 (Q * Q) v) = _
      rw [← hsym]
      simp only [Matrix.toLpLin_apply, hQ2w]
      change inner ℂ ((mu ^ 2 : ℝ) • w) v = _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
      simp
    have heq : (((mu ^ 2 - lam ^ 2 : ℝ) : ℂ)) * inner ℂ w v = 0 := by
      push_cast at hinner1 hinner2 ⊢
      linear_combination hinner2.symm.trans hinner1
    rcases mul_eq_zero.mp heq with h0 | h0
    · have h0' : mu ^ 2 - lam ^ 2 = 0 := by exact_mod_cast h0
      have hmul : (mu - lam) * (mu + lam) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hml | hpl
      · simp [hml]
      · have hmu0 : mu = 0 := by linarith
        have hlam0 : lam = 0 := by linarith
        simp [hmu0, hlam0]
    · simp [h0]
  -- Now compute `Q *ᵥ v = lam • v`
  have hQv : Q *ᵥ ⇑v = lam • ⇑v := by
    have h1 : WithLp.toLp 2 (Q *ᵥ ⇑v) = WithLp.toLp 2 (lam • ⇑v) := by
      conv_lhs => rw [hv_exp]
      change Matrix.toLpLin 2 2 Q (∑ j, inner ℂ (hQ.isHermitian.eigenvectorBasis j) v •
        hQ.isHermitian.eigenvectorBasis j) = lam • v
      rw [map_sum]
      conv_rhs => rw [hv_exp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      change inner ℂ (hQ.isHermitian.eigenvectorBasis j) v •
        WithLp.toLp 2 (Q *ᵥ ⇑(hQ.isHermitian.eigenvectorBasis j)) =
        lam • (inner ℂ (hQ.isHermitian.eigenvectorBasis j) v • hQ.isHermitian.eigenvectorBasis j)
      rw [hQ.isHermitian.mulVec_eigenvectorBasis j]
      have hcj := hcoeff j
      rw [Complex.real_smul] at hcj
      push_cast at hcj
      have hcj' : ((hQ.isHermitian.eigenvalues j : ℂ) *
          inner ℂ (hQ.isHermitian.eigenvectorBasis j) v) =
          ((lam : ℂ) * inner ℂ (hQ.isHermitian.eigenvectorBasis j) v) := by
        linear_combination hcj
      ext k
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      calc inner ℂ (hQ.isHermitian.eigenvectorBasis j) v *
            ((hQ.isHermitian.eigenvalues j : ℂ) * (hQ.isHermitian.eigenvectorBasis j).ofLp k)
          = ((hQ.isHermitian.eigenvalues j : ℂ) *
            inner ℂ (hQ.isHermitian.eigenvectorBasis j) v) *
            (hQ.isHermitian.eigenvectorBasis j).ofLp k := by ring
        _ = ((lam : ℂ) * inner ℂ (hQ.isHermitian.eigenvectorBasis j) v) *
            (hQ.isHermitian.eigenvectorBasis j).ofLp k := by rw [hcj']
        _ = (lam : ℂ) * (inner ℂ (hQ.isHermitian.eigenvectorBasis j) v *
            (hQ.isHermitian.eigenvectorBasis j).ofLp k) := by ring
    exact congr_arg WithLp.ofLp h1
  rw [hPv, hQv]

/-- For a positive semidefinite matrix `P`, `|P| = P`. -/
lemma matrixAbs_posSemidef_eq {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) :
    matrixAbs P = P := by
  apply posSemidef_eq_of_sq_eq (matrixAbs_posSemidef P) hP
  rw [matrixAbs_mul_self, hP.isHermitian.eq]

/-- Polar decomposition: every `A : Matrix (Fin n) (Fin n) ℂ` can be written as `U * |A|`
for some unitary matrix `U ∈ Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem exists_unitary_mul_matrixAbs (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, A = (U : Matrix (Fin n) (Fin n) ℂ) * matrixAbs A := by
  let h := Matrix.isHermitian_conjTranspose_mul_self A
  let s : Set (Fin n) := {j | 0 < singularValue A j}
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j =>
    (((singularValue A j)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (A *ᵥ ⇑(h.eigenvectorBasis j))
  have horth : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, v, inner_smul_left, inner_smul_right]
    have hinner : inner ℂ (WithLp.toLp 2 (A *ᵥ ⇑(h.eigenvectorBasis i)))
        (WithLp.toLp 2 (A *ᵥ ⇑(h.eigenvectorBasis j))) =
        ((h.eigenvalues j : ℝ) : ℂ) *
          inner ℂ (h.eigenvectorBasis i) (h.eigenvectorBasis j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm, dotProduct_comm (h.eigenvectorBasis j).ofLp]
      change star (A *ᵥ ⇑(h.eigenvectorBasis i)) ⬝ᵥ (A *ᵥ ⇑(h.eigenvectorBasis j)) = _
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, h.mulVec_eigenvectorBasis j, dotProduct_smul,
        Complex.real_smul]
    rw [hinner]
    have hbas : inner ℂ (h.eigenvectorBasis i) (h.eigenvectorBasis j) = if i = j then 1 else 0 := by
      have := h.eigenvectorBasis.orthonormal
      rw [orthonormal_iff_ite] at this
      exact this i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < singularValue A i := hi
      have hsq : h.eigenvalues i = (singularValue A i) ^ 2 := (singularValue_sq A i).symm
      rw [ite_eq_left rfl] at hbas
      simp only [hbas, mul_one, hsq, ↓reduceIte, Complex.conj_ofReal]
      norm_cast
      field_simp [ne_of_gt hpos]
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun heq => hij (congr_arg Subtype.val heq)
      rw [ite_eq_right hij] at hbas
      simp [hbas, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let W : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨W * star h.eigenvectorUnitary, ?_⟩
  apply Matrix.toEuclideanLin.injective
  apply (h.eigenvectorBasis.toBasis).ext
  intro j
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis, Submonoid.coe_mul,
    Unitary.coe_star]
  have hAbs : matrixAbs A *ᵥ ⇑(h.eigenvectorBasis j) =
      (singularValue A j : ℂ) • ⇑(h.eigenvectorBasis j) := by
    unfold matrixAbs singularValue
    exact spectralFun_mulVec_eigenvectorBasis h (fun x => (Real.sqrt x : ℂ)) j
  have hWcol : (W : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single j 1 = ⇑(b j) := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hRHS : ((W : Matrix (Fin n) (Fin n) ℂ) *
      star (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * matrixAbs A) *ᵥ
      ⇑(h.eigenvectorBasis j) = (singularValue A j : ℂ) • ⇑(b j) := by
    rw [← Matrix.mulVec_mulVec, hAbs, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      h.star_eigenvectorUnitary_mulVec, hWcol]
  rw [hRHS]
  by_cases hj : 0 < singularValue A j
  · have hbj : b j = v j := hb j hj
    rw [hbj]
    ext k
    simp only [v, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hne : (singularValue A j : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hj
    push_cast
    field_simp [hne]
  · have h0 : singularValue A j = 0 := le_antisymm (not_lt.mp hj) (singularValue_nonneg A j)
    have hlam0 : h.eigenvalues j = 0 := by
      rw [← singularValue_sq A j, h0, sq, mul_zero]
    have hAv0 : WithLp.toLp 2 (A *ᵥ ⇑(h.eigenvectorBasis j)) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (A *ᵥ ⇑(h.eigenvectorBasis j)) ⬝ᵥ (A *ᵥ ⇑(h.eigenvectorBasis j)) = 0
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, h.mulVec_eigenvectorBasis j, hlam0, zero_smul,
        dotProduct_zero]
    rw [h0, Complex.ofReal_zero, zero_smul, hAv0]
    rfl

end SpectralCalculus

/-! ### Section 2: Unitary Invariance, Schatten Hölder Inequality, and `p = 1` Triangle Inequality -/

section SchattenHolderAndP1

variable {n : ℕ}

/-- Unitary conjugation preserves `charpoly`. -/
lemma charpoly_unitary_conj (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ)).charpoly =
      A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- Unitary left multiplication preserves singular values pointwise. -/
lemma singularValue_unitary_mul (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    singularValue ((U : Matrix (Fin n) (Fin n) ℂ) * A) i = singularValue A i := by
  unfold singularValue
  apply congrArg Real.sqrt
  have hEq : (((U : Matrix (Fin n) (Fin n) ℂ) * A)ᴴ *
      ((U : Matrix (Fin n) (Fin n) ℂ) * A)) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ,
      ← Matrix.star_eq_conjTranspose (U : Matrix (Fin n) (Fin n) ℂ),
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hEig := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
    (Matrix.isHermitian_conjTranspose_mul_self ((U : Matrix (Fin n) (Fin n) ℂ) * A))
    (Matrix.isHermitian_conjTranspose_mul_self A)).mpr (by rw [hEq])
  exact congr_fun hEig i

/-- Unitary right multiplication preserves singular values pointwise. -/
lemma singularValue_mul_unitary (A : Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    singularValue (A * (V : Matrix (Fin n) (Fin n) ℂ)) i = singularValue A i := by
  unfold singularValue
  apply congrArg Real.sqrt
  have hEq : ((A * (V : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      (A * (V : Matrix (Fin n) (Fin n) ℂ))).charpoly = (Aᴴ * A).charpoly := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A,
      ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc]
    have := charpoly_unitary_conj (star V) (Aᴴ * A)
    simpa [Unitary.coe_star, star_star] using this
  have hEig := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
    (Matrix.isHermitian_conjTranspose_mul_self (A * (V : Matrix (Fin n) (Fin n) ℂ)))
    (Matrix.isHermitian_conjTranspose_mul_self A)).mpr hEq
  exact congr_fun hEig i

lemma schattenNorm_unitary_mul (p : ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p ((U : Matrix (Fin n) (Fin n) ℂ) * A) = schattenNorm p A := by
  unfold schattenNorm
  simp_rw [singularValue_unitary_mul]

lemma schattenNorm_mul_unitary (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix.unitaryGroup (Fin n) ℂ) :
    schattenNorm p (A * (V : Matrix (Fin n) (Fin n) ℂ)) = schattenNorm p A := by
  unfold schattenNorm
  simp_rw [singularValue_mul_unitary]

/-- For a Hermitian matrix `H` and any `f : ℝ → ℝ` nonnegative on `H`'s eigenvalues,
the sum of `p`-th powers of singular values of `spectralFun hH f` equals `∑ i, (f (λ_i))^p`. -/
lemma sum_singularValue_rpow_spectralFun {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hH.eigenvalues i)) (p : ℝ) :
    ∑ i : Fin n, (singularValue (spectralFun hH (fun x => (f x : ℂ))) i) ^ p =
      ∑ i : Fin n, (f (hH.eigenvalues i)) ^ p := by
  set B := spectralFun hH (fun x => (f x : ℂ))
  have hB2 : Bᴴ * B = spectralFun hH (fun x => ((f x ^ 2 : ℝ) : ℂ)) := by
    rw [spectralFun_conjTranspose, spectralFun_mul]
    congr 1; ext x; simp [sq]
  let c : Fin n → ℂ := fun i => ((f (hH.eigenvalues i) ^ 2 : ℝ) : ℂ)
  have hchar : (Bᴴ * B).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (c i)) := by
    rw [hB2]
    unfold spectralFun
    rw [charpoly_unitary_conj, Matrix.charpoly_diagonal]
  have hroots1 := (Matrix.isHermitian_conjTranspose_mul_self B).roots_charpoly_eq_eigenvalues
  have hroots2 : (Bᴴ * B).charpoly.roots =
      Multiset.map c Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmult : Multiset.map (fun i => (((Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues i : ℝ) : ℂ))
      Finset.univ.val =
      Multiset.map c Finset.univ.val := by
    simpa [Function.comp_def] using hroots1.symm.trans hroots2
  have hmap := congr_arg (Multiset.map (fun z : ℂ => (Real.sqrt z.re) ^ p)) hmult
  simp only [Multiset.map_map, Function.comp_def, c, Complex.ofReal_re] at hmap
  have hsum := congr_arg Multiset.sum hmap
  change ∑ i : Fin n, (singularValue B i) ^ p =
    ∑ i : Fin n, (Real.sqrt (f (hH.eigenvalues i) ^ 2)) ^ p at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sqrt_sq (hf i)]

lemma schattenNorm_spectralFun_of_nonneg {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hH.eigenvalues i)) (p : ℝ) :
    schattenNorm p (spectralFun hH (fun x => (f x : ℂ))) =
      (∑ i : Fin n, (f (hH.eigenvalues i)) ^ p) ^ (1 / p) := by
  unfold schattenNorm
  rw [sum_singularValue_rpow_spectralFun hH f hf p]

/-- For a positive semidefinite matrix `P`, `‖P‖_p = (∑ i, (λ_i(P))^p)^(1/p)`. -/
lemma schattenNorm_posSemidef {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (p : ℝ) :
    schattenNorm p P = (∑ i : Fin n, (hP.isHermitian.eigenvalues i) ^ p) ^ (1 / p) := by
  conv_lhs => rw [← spectralFun_id hP.isHermitian]
  exact schattenNorm_spectralFun_of_nonneg hP.isHermitian id hP.eigenvalues_nonneg p

lemma schattenNorm_one_posSemidef {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) :
    schattenNorm 1 P = (Matrix.trace P).re := by
  rw [schattenNorm_posSemidef hP 1, trace_posSemidef_re hP]
  simp [Real.rpow_one]

/-- Row sum of squared norms of a unitary matrix equals `1`. -/
lemma unitary_sum_norm_sq_row (W : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    ∑ j : Fin n, ‖(W : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 = 1 := by
  have h := congr_fun (congr_fun (Unitary.coe_mul_star_self W) i) i
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h
  have hre := congr_arg Complex.re h
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmul : (W : Matrix (Fin n) (Fin n) ℂ) i j *
      (starRingEnd ℂ) ((W : Matrix (Fin n) (Fin n) ℂ) i j) =
      ((‖(W : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.star_def, hmul, Complex.ofReal_re]

/-- Column sum of squared norms of a unitary matrix equals `1`. -/
lemma unitary_sum_norm_sq_col (W : Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) :
    ∑ i : Fin n, ‖(W : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 = 1 := by
  have h := congr_fun (congr_fun (Unitary.coe_star_mul_self W) j) j
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply] at h
  have hre := congr_arg Complex.re h
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul : (starRingEnd ℂ) ((W : Matrix (Fin n) (Fin n) ℂ) i j) *
      (W : Matrix (Fin n) (Fin n) ℂ) i j =
      ((‖(W : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.star_def, hmul, Complex.ofReal_re]

/-- Core doubly-substochastic trace bound: for any `X, Y : Matrix (Fin n) (Fin n) ℂ`,
there exist weights `d : Fin n × Fin n → ℝ` with `0 ≤ d`, `∑ j, d (i, j) ≤ 1`,
`∑ i, d (i, j) ≤ 1`, such that `‖Tr(X * Y)‖ ≤ ∑ p, d p * singularValue X p.1 * singularValue Y p.2`. -/
lemma norm_trace_mul_le_doubly_substochastic (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∃ d : Fin n × Fin n → ℝ,
      (∀ p, 0 ≤ d p) ∧
      (∀ i, ∑ j : Fin n, d (i, j) ≤ 1) ∧
      (∀ j, ∑ i : Fin n, d (i, j) ≤ 1) ∧
      ‖Matrix.trace (X * Y)‖ ≤
        ∑ p : Fin n × Fin n, d p * singularValue X p.1 * singularValue Y p.2 := by
  obtain ⟨UX, hUX⟩ := exists_unitary_mul_matrixAbs X
  obtain ⟨UY, hUY⟩ := exists_unitary_mul_matrixAbs Y
  let hX := Matrix.isHermitian_conjTranspose_mul_self X
  let hY := Matrix.isHermitian_conjTranspose_mul_self Y
  let VX := hX.eigenvectorUnitary
  let VY := hY.eigenvectorUnitary
  let W : Matrix.unitaryGroup (Fin n) ℂ := star VY * UX * VX
  let W' : Matrix.unitaryGroup (Fin n) ℂ := star VX * UY * VY
  have htr : Matrix.trace (X * Y) =
      ∑ p : Fin n × Fin n,
        (W : Matrix (Fin n) (Fin n) ℂ) p.2 p.1 *
        (W' : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 *
        (singularValue X p.1 : ℂ) * (singularValue Y p.2 : ℂ) := by
    have hX' : X = (UX : Matrix (Fin n) (Fin n) ℂ) * (VX : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i => (singularValue X i : ℂ)) *
        star (VX : Matrix (Fin n) (Fin n) ℂ) := by
      conv_lhs => rw [hUX]
      unfold matrixAbs spectralFun singularValue
      simp only [Matrix.mul_assoc]
      unfold VX hX
      rfl
    have hY' : Y = (UY : Matrix (Fin n) (Fin n) ℂ) * (VY : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun j => (singularValue Y j : ℂ)) *
        star (VY : Matrix (Fin n) (Fin n) ℂ) := by
      conv_lhs => rw [hUY]
      unfold matrixAbs spectralFun singularValue
      simp only [Matrix.mul_assoc]
      unfold VY hY
      rfl
    have hcyc : Matrix.trace (X * Y) =
        Matrix.trace ((W : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun i => (singularValue X i : ℂ)) *
          (W' : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun j => (singularValue Y j : ℂ))) := by
      conv_lhs => rw [hX', hY']
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (star (VY : Matrix (Fin n) (Fin n) ℂ))]
      simp only [W, W', Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨fun p => ‖(W : Matrix (Fin n) (Fin n) ℂ) p.2 p.1‖ *
      ‖(W' : Matrix (Fin n) (Fin n) ℂ) p.1 p.2‖, ?_, ?_, ?_, ?_⟩
  · intro p; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro i
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun j => ‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖)
      (fun j => ‖(W' : Matrix (Fin n) (Fin n) ℂ) i j‖)
    rw [unitary_sum_norm_sq_col W i, unitary_sum_norm_sq_row W' i, Real.sqrt_one, mul_one] at hcs
    exact hcs
  · intro j
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => ‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖)
      (fun i => ‖(W' : Matrix (Fin n) (Fin n) ℂ) i j‖)
    rw [unitary_sum_norm_sq_row W j, unitary_sum_norm_sq_col W' j, Real.sqrt_one, mul_one] at hcs
    exact hcs
  · rw [htr]
    calc ‖∑ p : Fin n × Fin n,
            (W : Matrix (Fin n) (Fin n) ℂ) p.2 p.1 *
            (W' : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 *
            (singularValue X p.1 : ℂ) * (singularValue Y p.2 : ℂ)‖
        ≤ ∑ p : Fin n × Fin n,
            ‖(W : Matrix (Fin n) (Fin n) ℂ) p.2 p.1 *
            (W' : Matrix (Fin n) (Fin n) ℂ) p.1 p.2 *
            (singularValue X p.1 : ℂ) * (singularValue Y p.2 : ℂ)‖ := norm_sum_le _ _
      _ = ∑ p : Fin n × Fin n,
            (‖(W : Matrix (Fin n) (Fin n) ℂ) p.2 p.1‖ *
            ‖(W' : Matrix (Fin n) (Fin n) ℂ) p.1 p.2‖) *
            singularValue X p.1 * singularValue Y p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (singularValue_nonneg _ _)]

/-- Schatten `(∞, 1)` Hölder inequality: if `∀ i, singularValue X i ≤ M` with `0 ≤ M`,
then `‖Tr(X * Y)‖ ≤ M * ‖Y‖_1`. -/
theorem norm_trace_mul_le_op_mul_schattenOne (X Y : Matrix (Fin n) (Fin n) ℂ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i : Fin n, singularValue X i ≤ M) :
    ‖Matrix.trace (X * Y)‖ ≤ M * schattenNorm 1 Y := by
  obtain ⟨d, hd0, _, hdcol, htr⟩ := norm_trace_mul_le_doubly_substochastic X Y
  rw [schattenNorm_one]
  calc ‖Matrix.trace (X * Y)‖
      ≤ ∑ p : Fin n × Fin n, d p * singularValue X p.1 * singularValue Y p.2 := htr
    _ ≤ ∑ p : Fin n × Fin n, d p * M * singularValue Y p.2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        gcongr
        · exact singularValue_nonneg Y p.2
        · exact hd0 p
        · exact hM p.1
    _ = M * ∑ j : Fin n, (∑ i : Fin n, d (i, j)) * singularValue Y j := by
        rw [Fintype.sum_prod_type_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ M * ∑ j : Fin n, 1 * singularValue Y j := by
        gcongr with j _
        · exact singularValue_nonneg Y j
        · exact hdcol j
    _ = M * ∑ j : Fin n, singularValue Y j := by simp

/-- Full Schatten `(q, p)` Hölder inequality for conjugate exponents `1 < p, q`, `1/p + 1/q = 1`:
`‖Tr(X * Y)‖ ≤ ‖X‖_q * ‖Y‖_p`. -/
theorem norm_trace_mul_le_schattenHolder (X Y : Matrix (Fin n) (Fin n) ℂ)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖Matrix.trace (X * Y)‖ ≤ schattenNorm q X * schattenNorm p Y := by
  obtain ⟨d, hd0, hdrow, hdcol, htr⟩ := norm_trace_mul_le_doubly_substochastic X Y
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have h1p : 0 < 1 / p := one_div_pos.mpr hp_pos
  have h1q : 0 < 1 / q := one_div_pos.mpr hq_pos
  have hsplit : ∀ r : Fin n × Fin n,
      d r * singularValue X r.1 * singularValue Y r.2 =
        (d r ^ (1 / q) * singularValue X r.1) * (d r ^ (1 / p) * singularValue Y r.2) := by
    intro r
    have hpow : d r ^ (1 / q) * d r ^ (1 / p) = d r := by
      by_cases hdr : d r = 0
      · rw [hdr, Real.zero_rpow (ne_of_gt h1q), zero_mul]
      · have hpos : 0 < d r := lt_of_le_of_ne (hd0 r) (Ne.symm hdr)
        rw [← Real.rpow_add hpos, add_comm, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    calc d r * singularValue X r.1 * singularValue Y r.2
        = (d r ^ (1 / q) * d r ^ (1 / p)) * singularValue X r.1 * singularValue Y r.2 := by
            rw [hpow]
      _ = (d r ^ (1 / q) * singularValue X r.1) * (d r ^ (1 / p) * singularValue Y r.2) := by ring
  have hHolder := Real.inner_le_Lp_mul_Lq (s := (Finset.univ : Finset (Fin n × Fin n)))
    (f := fun r => d r ^ (1 / q) * singularValue X r.1)
    (g := fun r => d r ^ (1 / p) * singularValue Y r.2) hpq.symm
  have hLHS : ∑ r : Fin n × Fin n, d r * singularValue X r.1 * singularValue Y r.2 =
      ∑ r : Fin n × Fin n,
        (d r ^ (1 / q) * singularValue X r.1) * (d r ^ (1 / p) * singularValue Y r.2) :=
    Finset.sum_congr rfl fun r _ => hsplit r
  have hBoundX : (∑ r : Fin n × Fin n, |d r ^ (1 / q) * singularValue X r.1| ^ q) ^ (1 / q) ≤
      schattenNorm q X := by
    unfold schattenNorm
    gcongr
    calc ∑ r : Fin n × Fin n, |d r ^ (1 / q) * singularValue X r.1| ^ q
        = ∑ r : Fin n × Fin n, d r * (singularValue X r.1) ^ q := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hd0 r) _) (singularValue_nonneg X r.1)),
            Real.mul_rpow (Real.rpow_nonneg (hd0 r) _) (singularValue_nonneg X r.1),
            ← Real.rpow_mul (hd0 r), one_div_mul_cancel (ne_of_gt hq_pos), Real.rpow_one]
      _ = ∑ i : Fin n, (∑ j : Fin n, d (i, j)) * (singularValue X i) ^ q := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
      _ ≤ ∑ i : Fin n, 1 * (singularValue X i) ^ q := by
          gcongr with i _
          · exact Real.rpow_nonneg (singularValue_nonneg X i) q
          · exact hdrow i
      _ = ∑ i : Fin n, (singularValue X i) ^ q := by simp
  have hBoundY : (∑ r : Fin n × Fin n, |d r ^ (1 / p) * singularValue Y r.2| ^ p) ^ (1 / p) ≤
      schattenNorm p Y := by
    unfold schattenNorm
    gcongr
    calc ∑ r : Fin n × Fin n, |d r ^ (1 / p) * singularValue Y r.2| ^ p
        = ∑ r : Fin n × Fin n, d r * (singularValue Y r.2) ^ p := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hd0 r) _) (singularValue_nonneg Y r.2)),
            Real.mul_rpow (Real.rpow_nonneg (hd0 r) _) (singularValue_nonneg Y r.2),
            ← Real.rpow_mul (hd0 r), one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
      _ = ∑ j : Fin n, (∑ i : Fin n, d (i, j)) * (singularValue Y j) ^ p := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ ≤ ∑ j : Fin n, 1 * (singularValue Y j) ^ p := by
          gcongr with j _
          · exact Real.rpow_nonneg (singularValue_nonneg Y j) p
          · exact hdcol j
      _ = ∑ j : Fin n, (singularValue Y j) ^ p := by simp
  calc ‖Matrix.trace (X * Y)‖
      ≤ ∑ r : Fin n × Fin n, d r * singularValue X r.1 * singularValue Y r.2 := htr
    _ = ∑ r : Fin n × Fin n,
          (d r ^ (1 / q) * singularValue X r.1) * (d r ^ (1 / p) * singularValue Y r.2) := hLHS
    _ ≤ (∑ r : Fin n × Fin n, |d r ^ (1 / q) * singularValue X r.1| ^ q) ^ (1 / q) *
        (∑ r : Fin n × Fin n, |d r ^ (1 / p) * singularValue Y r.2| ^ p) ^ (1 / p) := hHolder
    _ ≤ schattenNorm q X * schattenNorm p Y := by
        gcongr
        exact schattenNorm_nonneg q X

/-- **Lemma 1 (`p = 1` Triangle Inequality — all `n, m`):**
`‖∑ k, A k‖_1 ≤ ‖∑ k, |A k|‖_1`. -/
theorem schattenNorm_one_sum_le {m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 1 (∑ k : Fin m, A k) ≤ schattenNorm 1 (∑ k : Fin m, matrixAbs (A k)) := by
  set S := ∑ k : Fin m, A k
  obtain ⟨U, hU⟩ := exists_unitary_mul_matrixAbs S
  have hAbs_eq : matrixAbs S = star (U : Matrix (Fin n) (Fin n) ℂ) * S := by
    conv_rhs => rw [hU]
    rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hLHS : schattenNorm 1 S = (Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℂ) * S)).re := by
    rw [← hAbs_eq, trace_matrixAbs, Complex.re_sum, schattenNorm_one]
    simp
  have hH_psd : (∑ k : Fin m, matrixAbs (A k)).PosSemidef := by
    have h0 : (0 : Matrix (Fin n) (Fin n) ℂ).PosSemidef := Matrix.PosSemidef.zero
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (matrixAbs_posSemidef (A a)).add ih
  have hRHS : schattenNorm 1 (∑ k : Fin m, matrixAbs (A k)) =
      ∑ k : Fin m, schattenNorm 1 (A k) := by
    rw [schattenNorm_one_posSemidef hH_psd, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trace_matrixAbs, Complex.re_sum, schattenNorm_one]
    simp
  have hUstar_sv : ∀ i : Fin n, singularValue (star (U : Matrix (Fin n) (Fin n) ℂ)) i ≤ 1 := by
    intro i
    have h1 : singularValue (star (U : Matrix (Fin n) (Fin n) ℂ) * 1) i =
        singularValue (1 : Matrix (Fin n) (Fin n) ℂ) i :=
      singularValue_unitary_mul (star U) 1 i
    rw [Matrix.mul_one] at h1
    rw [h1]
    unfold singularValue
    let hone := Matrix.isHermitian_conjTranspose_mul_self (1 : Matrix (Fin n) (Fin n) ℂ)
    have hmv : ((1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * 1) *ᵥ ⇑(hone.eigenvectorBasis i) =
        ⇑(hone.eigenvectorBasis i) := by simp
    have heq := hone.eigenvalues_eq i
    rw [hmv, dotProduct_comm (star _), ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hone.eigenvectorBasis.orthonormal.1 i] at heq
    norm_num at heq
    simp [heq]
  rw [hLHS, hRHS]
  have hmul_sum : star (U : Matrix (Fin n) (Fin n) ℂ) * S =
      ∑ k : Fin m, star (U : Matrix (Fin n) (Fin n) ℂ) * A k := by
    simp [S, Finset.mul_sum]
  rw [hmul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc (Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℂ) * A k)).re
      ≤ ‖Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℂ) * A k)‖ := Complex.re_le_norm _
    _ ≤ 1 * schattenNorm 1 (A k) :=
        norm_trace_mul_le_op_mul_schattenOne _ _ zero_le_one hUstar_sv
    _ = schattenNorm 1 (A k) := one_mul _

end SchattenHolderAndP1

/-! ### Section 3: Lemma 2 (`p = 2` Lee Constant — All `n`, All `m ≥ 1`) -/

section LeeConstantP2

variable {n : ℕ}

/-- `‖A‖_2 = ‖|A|‖_2`. -/
lemma schattenNorm_two_matrixAbs (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (matrixAbs A) = schattenNorm 2 A := by
  have hsq : (schattenNorm 2 (matrixAbs A)) ^ 2 = (schattenNorm 2 A) ^ 2 := by
    rw [schattenNorm_two_sq, schattenNorm_two_sq, (matrixAbs_isHermitian A).eq, matrixAbs_mul_self]
  nlinarith [schattenNorm_nonneg 2 (matrixAbs A), schattenNorm_nonneg 2 A]

/-- `‖Aᴴ‖_2 = ‖A‖_2`. -/
lemma schattenNorm_two_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 Aᴴ = schattenNorm 2 A := by
  have hsq : (schattenNorm 2 Aᴴ) ^ 2 = (schattenNorm 2 A) ^ 2 := by
    rw [schattenNorm_two_sq, schattenNorm_two_sq, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  nlinarith [schattenNorm_nonneg 2 Aᴴ, schattenNorm_nonneg 2 A]

/-- Pairwise trace bound for `p = 2`:
`‖Tr(Aᴴ * B)‖ ≤ √(‖|A|‖_2 * ‖|B|‖_2) * √((Tr(|A| * |B|)).re)`. -/
lemma norm_trace_conjTranspose_mul_le_sqrt (A B : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (Matrix.trace (matrixAbs A * matrixAbs B)).re ∧
    ‖Matrix.trace (Aᴴ * B)‖ ≤
      Real.sqrt (schattenNorm 2 (matrixAbs A) * schattenNorm 2 (matrixAbs B)) *
        Real.sqrt (Matrix.trace (matrixAbs A * matrixAbs B)).re := by
  obtain ⟨UA, hUA⟩ := exists_unitary_mul_matrixAbs A
  obtain ⟨UB, hUB⟩ := exists_unitary_mul_matrixAbs B
  let PA := matrixAbs A
  let PB := matrixAbs B
  have hPA_psd := matrixAbs_posSemidef A
  have hPB_psd := matrixAbs_posSemidef B
  let QA := spectralFun hPA_psd.isHermitian (fun x => (Real.sqrt x : ℂ))
  let QB := spectralFun hPB_psd.isHermitian (fun x => (Real.sqrt x : ℂ))
  have hQA_herm : QA.IsHermitian := spectralFun_isHermitian_ofReal _ _
  have hQB_herm : QB.IsHermitian := spectralFun_isHermitian_ofReal _ _
  have hQA_sq : QA * QA = PA := by
    change spectralFun hPA_psd.isHermitian (fun x => (Real.sqrt x : ℂ)) *
      spectralFun hPA_psd.isHermitian (fun x => (Real.sqrt x : ℂ)) = PA
    rw [spectralFun_mul]
    have : spectralFun hPA_psd.isHermitian (fun x => (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ)) =
        spectralFun hPA_psd.isHermitian (fun x => (x : ℂ)) := by
      unfold spectralFun
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; norm_cast
        exact Real.mul_self_sqrt (hPA_psd.eigenvalues_nonneg i)
      · simp [hij]
    rw [this, spectralFun_id]
  have hQB_sq : QB * QB = PB := by
    change spectralFun hPB_psd.isHermitian (fun x => (Real.sqrt x : ℂ)) *
      spectralFun hPB_psd.isHermitian (fun x => (Real.sqrt x : ℂ)) = PB
    rw [spectralFun_mul]
    have : spectralFun hPB_psd.isHermitian (fun x => (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ)) =
        spectralFun hPB_psd.isHermitian (fun x => (x : ℂ)) := by
      unfold spectralFun
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; norm_cast
        exact Real.mul_self_sqrt (hPB_psd.eigenvalues_nonneg i)
      · simp [hij]
    rw [this, spectralFun_id]
  let X := QA * star (UA : Matrix (Fin n) (Fin n) ℂ) * (UB : Matrix (Fin n) (Fin n) ℂ) * QB
  let Y := QB * QA
  have hY_norm_sq : (schattenNorm 2 Y) ^ 2 = (Matrix.trace (PA * PB)).re := by
    rw [schattenNorm_two_sq]
    have h1 : Yᴴ * Y = QA * PB * QA := by
      simp only [Y, Matrix.conjTranspose_mul, hQA_herm.eq, hQB_herm.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc QB QB QA, hQB_sq]
    rw [h1, Matrix.trace_mul_comm (QA * PB) QA, ← Matrix.mul_assoc QA QA PB, hQA_sq]
  have ht_nonneg : 0 ≤ (Matrix.trace (PA * PB)).re := by
    rw [← hY_norm_sq]; exact sq_nonneg _
  have hY_norm : schattenNorm 2 Y = Real.sqrt (Matrix.trace (PA * PB)).re := by
    rw [← hY_norm_sq, Real.sqrt_sq (schattenNorm_nonneg 2 Y)]
  have hX_norm_sq : (schattenNorm 2 X) ^ 2 ≤ schattenNorm 2 PA * schattenNorm 2 PB := by
    rw [schattenNorm_two_sq]
    let W : Matrix.unitaryGroup (Fin n) ℂ := star UB * UA
    have hX_tr : Matrix.trace (Xᴴ * X) =
        Matrix.trace (PB * ((W : Matrix (Fin n) (Fin n) ℂ) * PA *
          star (W : Matrix (Fin n) (Fin n) ℂ))) := by
      have hXconj : Xᴴ = QB * (W : Matrix (Fin n) (Fin n) ℂ) * QA := by
        simp only [X, W, Matrix.conjTranspose_mul, hQA_herm.eq, hQB_herm.eq,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
          Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]
      have hXeq : X = QA * star (W : Matrix (Fin n) (Fin n) ℂ) * QB := by
        simp only [X, W, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star,
          Matrix.mul_assoc]
      rw [hXconj, hXeq]
      calc Matrix.trace (QB * ↑W * QA * (QA * star ↑W * QB))
          = Matrix.trace ((QB * ↑W * (QA * QA) * star ↑W) * QB) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (QB * (QB * ↑W * PA * star ↑W)) := by
              rw [hQA_sq, Matrix.trace_mul_comm]
        _ = Matrix.trace ((QB * QB) * (↑W * PA * star ↑W)) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (PB * (↑W * PA * star ↑W)) := by rw [hQB_sq]
    rw [hX_tr]
    have h22 : Real.HolderConjugate 2 2 := by
      constructor <;> norm_num
    calc (Matrix.trace (PB * ((W : Matrix (Fin n) (Fin n) ℂ) * PA *
            star (W : Matrix (Fin n) (Fin n) ℂ)))).re
        ≤ ‖Matrix.trace (PB * ((W : Matrix (Fin n) (Fin n) ℂ) * PA *
            star (W : Matrix (Fin n) (Fin n) ℂ)))‖ := Complex.re_le_norm _
      _ ≤ schattenNorm 2 PB * schattenNorm 2 ((W : Matrix (Fin n) (Fin n) ℂ) * PA *
            star (W : Matrix (Fin n) (Fin n) ℂ)) :=
          norm_trace_mul_le_schattenHolder PB
            ((W : Matrix (Fin n) (Fin n) ℂ) * PA * star (W : Matrix (Fin n) (Fin n) ℂ)) h22
      _ = schattenNorm 2 PA * schattenNorm 2 PB := by
          have hWstar : star (W : Matrix (Fin n) (Fin n) ℂ) =
              ((star W : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
            Unitary.coe_star.symm
          rw [hWstar, schattenNorm_mul_unitary 2 ((W : Matrix (Fin n) (Fin n) ℂ) * PA) (star W),
            schattenNorm_unitary_mul 2 W PA, mul_comm]
  have hX_norm : schattenNorm 2 X ≤ Real.sqrt (schattenNorm 2 PA * schattenNorm 2 PB) := by
    rw [← Real.sqrt_sq (schattenNorm_nonneg 2 X)]
    exact Real.sqrt_le_sqrt hX_norm_sq
  have htr_eq : Matrix.trace (Aᴴ * B) = Matrix.trace (X * Y) := by
    have hAB : Aᴴ * B = PA * star (UA : Matrix (Fin n) (Fin n) ℂ) *
        (UB : Matrix (Fin n) (Fin n) ℂ) * PB := by
      conv_lhs => rw [hUA, hUB]
      rw [Matrix.conjTranspose_mul, hPA_psd.isHermitian.eq, ← Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_assoc]
      rfl
    rw [hAB, ← hQA_sq, ← hQB_sq]
    calc Matrix.trace (QA * QA * star ↑UA * ↑UB * (QB * QB))
        = Matrix.trace (QA * (QA * star ↑UA * ↑UB * QB * QB)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (QA * star ↑UA * ↑UB * QB * QB * QA) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (X * Y) := by simp only [X, Y, Matrix.mul_assoc]
  refine ⟨ht_nonneg, ?_⟩
  rw [htr_eq]
  have h22 : Real.HolderConjugate 2 2 := by
    constructor <;> norm_num
  calc ‖Matrix.trace (X * Y)‖
      ≤ schattenNorm 2 X * schattenNorm 2 Y := norm_trace_mul_le_schattenHolder X Y h22
    _ ≤ Real.sqrt (schattenNorm 2 PA * schattenNorm 2 PB) *
        Real.sqrt (Matrix.trace (PA * PB)).re := by
        rw [hY_norm]
        exact mul_le_mul_of_nonneg_right hX_norm (Real.sqrt_nonneg _)

/-- **Lemma 2 (`p = 2` Lee Constant — all `n`, all `m ≥ 1`):**
`‖∑ k, A k‖_2 ≤ √((1 + √m) / 2) * ‖∑ k, |A k|‖_2`. -/
theorem schattenNorm_two_sum_le {m : ℕ} (hm : 1 ≤ m) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (∑ k : Fin m, A k) ≤
      Real.sqrt ((1 + Real.sqrt (m : ℝ)) / 2) * schattenNorm 2 (∑ k : Fin m, matrixAbs (A k)) := by
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrtm : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_pos
  have hc_nonneg : 0 ≤ (1 + Real.sqrt (m : ℝ)) / 2 := by linarith
  -- Prove the squared inequality
  suffices hsq : (schattenNorm 2 (∑ k : Fin m, A k)) ^ 2 ≤
      ((1 + Real.sqrt (m : ℝ)) / 2) * (schattenNorm 2 (∑ k : Fin m, matrixAbs (A k))) ^ 2 by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (schattenNorm_nonneg 2 _), Real.sqrt_mul hc_nonneg,
      Real.sqrt_sq (schattenNorm_nonneg 2 _)] at h1
    exact h1
  let a : Fin m → ℝ := fun k => schattenNorm 2 (matrixAbs (A k))
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => schattenNorm_nonneg 2 _
  let t : Fin m × Fin m → ℝ := fun p => (Matrix.trace (matrixAbs (A p.1) * matrixAbs (A p.2))).re
  have ht_nonneg : ∀ p, 0 ≤ t p := fun p => (norm_trace_conjTranspose_mul_le_sqrt (A p.1) (A p.2)).1
  have hdiag_t : ∀ k, t (k, k) = (a k) ^ 2 := by
    intro k
    simp only [t, a, schattenNorm_two_sq, (matrixAbs_isHermitian (A k)).eq]
  let off : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let D : ℝ := ∑ k : Fin m, (a k) ^ 2
  let O : ℝ := ∑ p ∈ off, t p
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hO_nonneg : 0 ≤ O := Finset.sum_nonneg fun p _ => ht_nonneg p
  -- Expand `‖∑ P_k‖_2^2 = D + O`
  have hRHS_eq : (schattenNorm 2 (∑ k : Fin m, matrixAbs (A k))) ^ 2 = D + O := by
    rw [schattenNorm_two_sq, Matrix.conjTranspose_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, (matrixAbs_isHermitian _).eq]
    rw [Matrix.trace_sum, Complex.re_sum]
    simp_rw [Matrix.trace_sum, Complex.re_sum]
    change ∑ i : Fin m, ∑ j : Fin m, t (i, j) = D + O
    rw [← Fintype.sum_prod_type]
    have hsplit : ∑ p : Fin m × Fin m, t p =
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), t p) +
        (∑ p ∈ off, t p) := by
      have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m × Fin m))
        (fun p : Fin m × Fin m => p.1 = p.2) t).symm
      simpa [off] using this
    rw [hsplit]
    congr 1
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hdiag_t k]
  -- Expand `‖∑ A_k‖_2^2 ≤ D + ∑_{j ≠ k} √(a_j a_k) √(t_{jk})`
  have hLHS_le : (schattenNorm 2 (∑ k : Fin m, A k)) ^ 2 ≤
      D + ∑ p ∈ off, Real.sqrt (a p.1 * a p.2) * Real.sqrt (t p) := by
    rw [schattenNorm_two_sq, Matrix.conjTranspose_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Matrix.trace_sum, Complex.re_sum]
    simp_rw [Matrix.trace_sum, Complex.re_sum]
    let g : Fin m × Fin m → ℝ := fun p => (Matrix.trace ((A p.1)ᴴ * A p.2)).re
    change ∑ i : Fin m, ∑ j : Fin m, g (i, j) ≤ _
    rw [← Fintype.sum_prod_type]
    have hsplit : ∑ p : Fin m × Fin m, g p =
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), g p) +
        (∑ p ∈ off, g p) := by
      have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m × Fin m))
        (fun p : Fin m × Fin m => p.1 = p.2) g).symm
      simpa [off] using this
    rw [hsplit]
    have hdiag_eq : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), g p = D := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [g, a, schattenNorm_two_matrixAbs, schattenNorm_two_sq]
    rw [hdiag_eq]
    gcongr with p _
    exact (Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_le_sqrt (A p.1) (A p.2)).2
  -- Bound the off-diagonal sum by `√((m - 1) * D * O)`
  have hCS_off : ∑ p ∈ off, Real.sqrt (a p.1 * a p.2) * Real.sqrt (t p) ≤
      Real.sqrt (((m : ℝ) - 1) * D * O) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt off
      (fun p => Real.sqrt (a p.1 * a p.2)) (fun p => Real.sqrt (t p))
    have hsq1 : ∑ p ∈ off, (Real.sqrt (a p.1 * a p.2)) ^ 2 = ∑ p ∈ off, a p.1 * a p.2 :=
      Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (ha_nonneg p.1) (ha_nonneg p.2))
    have hsq2 : ∑ p ∈ off, (Real.sqrt (t p)) ^ 2 = O :=
      Finset.sum_congr rfl fun p _ => Real.sq_sqrt (ht_nonneg p)
    rw [hsq1, hsq2] at h1
    have hoff_a : ∑ p ∈ off, a p.1 * a p.2 ≤ ((m : ℝ) - 1) * D := by
      have htot : (∑ k : Fin m, a k) ^ 2 = D + ∑ p ∈ off, a p.1 * a p.2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        let f : Fin m × Fin m → ℝ := fun p => a p.1 * a p.2
        change ∑ i : Fin m, ∑ j : Fin m, f (i, j) = D + ∑ p ∈ off, f p
        rw [← Fintype.sum_prod_type]
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m × Fin m))
          (fun p : Fin m × Fin m => p.1 = p.2) f).symm
        rw [hsp]
        congr 1
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [f, sq]
      have hcs_m : (∑ k : Fin m, a k) ^ 2 ≤ (m : ℝ) * D := by
        have hcs1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m)) (fun _ => (1 : ℝ)) a
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs1
        have hsum_nonneg : 0 ≤ ∑ k : Fin m, a k := Finset.sum_nonneg fun k _ => ha_nonneg k
        calc (∑ k : Fin m, a k) ^ 2
            ≤ (Real.sqrt (m : ℝ) * Real.sqrt D) ^ 2 := by
              nlinarith [hcs1, Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg D]
          _ = (Real.sqrt (m : ℝ)) ^ 2 * (Real.sqrt D) ^ 2 := mul_pow _ _ _
          _ = (m : ℝ) * D := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hD_nonneg]
      linarith
    calc ∑ p ∈ off, Real.sqrt (a p.1 * a p.2) * Real.sqrt (t p)
        ≤ Real.sqrt (∑ p ∈ off, a p.1 * a p.2) * Real.sqrt O := h1
      _ ≤ Real.sqrt (((m : ℝ) - 1) * D) * Real.sqrt O :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hoff_a) (Real.sqrt_nonneg O)
      _ = Real.sqrt (((m : ℝ) - 1) * D * O) := by
          rw [← Real.sqrt_mul (mul_nonneg (by linarith) hD_nonneg)]
  -- Complete the square!
  rw [hRHS_eq]
  have hcomplete : D + Real.sqrt (((m : ℝ) - 1) * D * O) ≤
      ((1 + Real.sqrt (m : ℝ)) / 2) * (D + O) := by
    have h1 : 0 ≤ (Real.sqrt (m : ℝ) - 1) / 2 := by linarith
    have h2 : 0 ≤ (Real.sqrt (m : ℝ) + 1) / 2 := by linarith
    have hsq0 : 0 ≤ (Real.sqrt ((Real.sqrt (m : ℝ) - 1) / 2 * D) -
        Real.sqrt ((Real.sqrt (m : ℝ) + 1) / 2 * O)) ^ 2 := sq_nonneg _
    have hcross : 2 * Real.sqrt ((Real.sqrt (m : ℝ) - 1) / 2 * D) *
        Real.sqrt ((Real.sqrt (m : ℝ) + 1) / 2 * O) =
        Real.sqrt (((m : ℝ) - 1) * D * O) := by
      rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg h1 hD_nonneg)]
      have hprod : ((Real.sqrt (m : ℝ) - 1) / 2 * D) * ((Real.sqrt (m : ℝ) + 1) / 2 * O) =
          (1 / 4) * (((m : ℝ) - 1) * D * O) := by
        have hsq_m : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
        calc ((Real.sqrt (m : ℝ) - 1) / 2 * D) * ((Real.sqrt (m : ℝ) + 1) / 2 * O)
            = ((Real.sqrt (m : ℝ)) ^ 2 - 1) / 4 * (D * O) := by ring
          _ = (1 / 4) * (((m : ℝ) - 1) * D * O) := by rw [hsq_m]; ring
      rw [hprod, Real.sqrt_mul (by norm_num)]
      have hquarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hquarter]
      ring
    have hexp : (Real.sqrt ((Real.sqrt (m : ℝ) - 1) / 2 * D) -
        Real.sqrt ((Real.sqrt (m : ℝ) + 1) / 2 * O)) ^ 2 =
        (Real.sqrt (m : ℝ) - 1) / 2 * D - Real.sqrt (((m : ℝ) - 1) * D * O) +
        (Real.sqrt (m : ℝ) + 1) / 2 * O := by
      rw [sub_sq, Real.sq_sqrt (mul_nonneg h1 hD_nonneg), Real.sq_sqrt (mul_nonneg h2 hO_nonneg),
        hcross]
    linarith
  linarith

end LeeConstantP2

/-! ### Section 4: Theorem 3 (Hadamard Three-Lines Log-Convexity) -/

section HadamardThreeLines

variable {n : ℕ}

/-- Complex power on positive reals, extended by `0` at non-positive reals:
`cpowPos x w = if 0 < x then exp(w * log x) else 0`.
This function is entire in `w` for every `x : ℝ`. -/
noncomputable def cpowPos (x : ℝ) (w : ℂ) : ℂ :=
  if 0 < x then Complex.exp (w * (Real.log x : ℂ)) else 0

lemma differentiable_cpowPos (x : ℝ) : Differentiable ℂ (fun w => cpowPos x w) := by
  unfold cpowPos
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte]
    exact (differentiable_id.mul_const _).cexp
  · simp only [hx, ↓reduceIte]
    exact differentiable_const 0

lemma cpowPos_ofReal (x t : ℝ) :
    cpowPos x (t : ℂ) = if 0 < x then ((x ^ t : ℝ) : ℂ) else 0 := by
  unfold cpowPos
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte]
    rw [Real.rpow_def_of_pos hx, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]
  · simp [hx]

lemma cpowPos_add (x : ℝ) (w₁ w₂ : ℂ) :
    cpowPos x (w₁ + w₂) = cpowPos x w₁ * cpowPos x w₂ := by
  unfold cpowPos
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte, add_mul, Complex.exp_add]
  · simp [hx]

lemma norm_cpowPos (x : ℝ) (w : ℂ) :
    ‖cpowPos x w‖ = if 0 < x then x ^ w.re else 0 := by
  unfold cpowPos
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    rw [Real.rpow_def_of_pos hx, mul_comm]
  · simp [hx]

lemma cpowPos_conj_mul_self_imag (x : ℝ) (_hx : 0 < x) (t : ℝ) :
    star (Complex.exp (((t : ℂ) * Complex.I) * (Real.log x : ℂ))) *
      Complex.exp (((t : ℂ) * Complex.I) * (Real.log x : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : (starRingEnd ℂ) ((t : ℂ) * Complex.I * (Real.log x : ℂ)) +
      (t : ℂ) * Complex.I * (Real.log x : ℂ) = 0 := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [h, Complex.exp_zero]

/-- Range-projection domination: if `P_k` are PSD and `H = ∑ k, P_k`, then
`PH * P_k = P_k` and `P_k * PH = P_k`, where `PH` is the orthogonal projection onto `Ran(H)`. -/
lemma rangeProj_mul_summand_eq {m : ℕ} (P : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hP : ∀ k, (P k).PosSemidef) (hH : (∑ k : Fin m, P k).PosSemidef) (k : Fin m) :
    let PH := spectralFun hH.isHermitian (fun x => if 0 < x then 1 else 0)
    PH * P k = P k ∧ P k * PH = P k := by
  intro PH
  have hP_herm : PH.IsHermitian := by
    convert spectralFun_isHermitian_ofReal hH.isHermitian (fun x => if 0 < x then 1 else 0) using 2
    ext x; split_ifs <;> simp
  -- Show `P k * PH = P k` by checking on every eigenvector of `H`
  have hright : P k * PH = P k := by
    apply Matrix.toEuclideanLin.injective
    apply (hH.isHermitian.eigenvectorBasis.toBasis).ext
    intro j
    simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
    set v : EuclideanSpace ℂ (Fin n) := hH.isHermitian.eigenvectorBasis j
    set lam : ℝ := hH.isHermitian.eigenvalues j
    have hPv : PH *ᵥ ⇑v = (if 0 < lam then (1 : ℂ) else 0) • ⇑v :=
      spectralFun_mulVec_eigenvectorBasis hH.isHermitian (fun x => if 0 < x then 1 else 0) j
    rw [← Matrix.mulVec_mulVec, hPv]
    by_cases hpos : 0 < lam
    · simp [hpos]
    · have hlam0 : lam = 0 := le_antisymm (not_lt.mp hpos) (hH.eigenvalues_nonneg j)
      simp only [hpos, ↓reduceIte, zero_smul, Matrix.mulVec_zero]
      -- Show `P k *ᵥ ⇑v = 0`
      have hHv0 : (∑ l : Fin m, P l) *ᵥ ⇑v = 0 := by
        rw [hH.isHermitian.mulVec_eigenvectorBasis j]
        change lam • ⇑v = 0
        rw [hlam0, zero_smul]
      have hsum0 : ∑ l : Fin m, (star (⇑v) ⬝ᵥ (P l *ᵥ ⇑v)).re = 0 := by
        have h1 : star (⇑v) ⬝ᵥ ((∑ l : Fin m, P l) *ᵥ ⇑v) = 0 := by
          rw [hHv0, dotProduct_zero]
        rw [Matrix.sum_mulVec, dotProduct_sum] at h1
        have hre := congr_arg Complex.re h1
        simpa [Complex.re_sum] using hre
      have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (star (⇑v) ⬝ᵥ (P l *ᵥ ⇑v)).re :=
        fun l _ => (hP l).re_dotProduct_nonneg ⇑v
      have hPk0 : (star (⇑v) ⬝ᵥ (P k *ᵥ ⇑v)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 k (Finset.mem_univ k)
      -- Write `P k = Q * Q` with `Q` Hermitian
      let Q := spectralFun (hP k).isHermitian (fun x => (Real.sqrt x : ℂ))
      have hQ_herm : Q.IsHermitian := spectralFun_isHermitian_ofReal _ _
      have hQ_sq : Q * Q = P k := by
        change spectralFun (hP k).isHermitian (fun x => (Real.sqrt x : ℂ)) *
          spectralFun (hP k).isHermitian (fun x => (Real.sqrt x : ℂ)) = P k
        rw [spectralFun_mul]
        have : spectralFun (hP k).isHermitian (fun x => (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ)) =
            spectralFun (hP k).isHermitian (fun x => (x : ℂ)) := by
          unfold spectralFun; congr 2; ext a b
          by_cases hab : a = b
          · subst hab; simp only [Matrix.diagonal_apply_eq]; norm_cast
            exact Real.mul_self_sqrt ((hP k).eigenvalues_nonneg a)
          · simp [hab]
        rw [this, spectralFun_id]
      have hQv0 : WithLp.toLp 2 (Q *ᵥ ⇑v) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ)]
        have hre_inner : (inner ℂ (WithLp.toLp 2 (Q *ᵥ ⇑v)) (WithLp.toLp 2 (Q *ᵥ ⇑v))).re = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          change (star (Q *ᵥ ⇑v) ⬝ᵥ (Q *ᵥ ⇑v)).re = 0
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec, hQ_herm.eq, hQ_sq]
          exact hPk0
        have him_inner : (inner ℂ (WithLp.toLp 2 (Q *ᵥ ⇑v)) (WithLp.toLp 2 (Q *ᵥ ⇑v))).im = 0 := by
          simpa using inner_self_im (𝕜 := ℂ) (WithLp.toLp 2 (Q *ᵥ ⇑v))
        exact Complex.ext hre_inner him_inner
      have hQv0' : Q *ᵥ ⇑v = 0 := congr_arg WithLp.ofLp hQv0
      have hPkv0 : P k *ᵥ ⇑v = 0 := by
        rw [← hQ_sq, ← Matrix.mulVec_mulVec, hQv0', Matrix.mulVec_zero]
      rw [hPkv0]
  have hleft : PH * P k = P k := by
    have h := congr_arg Matrix.conjTranspose hright
    rw [Matrix.conjTranspose_mul, hP_herm.eq, (hP k).isHermitian.eq] at h
    exact h
  exact ⟨hleft, hright⟩

/-- Helper: `schattenNorm p (spectralFun hH (fun x => cpowPos x (t : ℂ)))` for `t > 0`, `p > 0`
and PSD `H`. -/
lemma schattenNorm_spectralFun_rpow {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef)
    {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    schattenNorm p (spectralFun hH.isHermitian (fun x => if 0 < x then ((x ^ t : ℝ) : ℂ) else 0)) =
      (schattenNorm (t * p) H) ^ t := by
  let f : ℝ → ℝ := fun x => if 0 < x then x ^ t else 0
  have hf : ∀ i, 0 ≤ f (hH.isHermitian.eigenvalues i) := by
    intro i; simp only [f]; split_ifs with h
    · exact Real.rpow_nonneg (le_of_lt h) t
    · exact le_refl 0
  have h1 : spectralFun hH.isHermitian (fun x => if 0 < x then ((x ^ t : ℝ) : ℂ) else 0) =
      spectralFun hH.isHermitian (fun x => (f x : ℂ)) := by
    congr 1; ext x; simp only [f]; split_ifs <;> simp
  rw [h1, schattenNorm_spectralFun_of_nonneg hH.isHermitian f hf p, schattenNorm_posSemidef hH (t * p)]
  have hsum : ∑ i : Fin n, (f (hH.isHermitian.eigenvalues i)) ^ p =
      ∑ i : Fin n, (hH.isHermitian.eigenvalues i) ^ (t * p) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f]
    by_cases hpos : 0 < hH.isHermitian.eigenvalues i
    · simp only [hpos, ↓reduceIte, ← Real.rpow_mul (le_of_lt hpos)]
    · have h0 : hH.isHermitian.eigenvalues i = 0 :=
        le_antisymm (not_lt.mp hpos) (hH.eigenvalues_nonneg i)
      rw [ite_eq_right hpos, h0, Real.zero_rpow (ne_of_gt hp),
        Real.zero_rpow (ne_of_gt (mul_pos ht hp))]
  rw [hsum, ← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (hH.eigenvalues_nonneg i) (t * p))]
  congr 1
  field_simp [ne_of_gt ht, ne_of_gt hp]

/-- Helper: `schattenNorm p (A * V)` when `A = spectralFun hH (fun x => cpowPos x w)` and `V` is unitary,
for `w.re > 0`. -/
lemma schattenNorm_spectralFun_cpowPos {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef)
    (w : ℂ) (hw : 0 < w.re) {q : ℝ} (hq : 0 < q) :
    schattenNorm q (spectralFun hH.isHermitian (fun x => cpowPos x w)) =
      (schattenNorm (w.re * q) H) ^ w.re := by
  let W : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨spectralFun hH.isHermitian (fun x =>
        if 0 < x then Complex.exp (((w.im : ℂ) * Complex.I) * (Real.log x : ℂ)) else 1),
      spectralFun_mem_unitary hH.isHermitian _ (fun i => by
        by_cases hpos : 0 < hH.isHermitian.eigenvalues i
        · simp only [hpos, ↓reduceIte]
          exact cpowPos_conj_mul_self_imag _ hpos w.im
        · simp [hpos])⟩
  have hfac : spectralFun hH.isHermitian (fun x => cpowPos x w) =
      (W : Matrix (Fin n) (Fin n) ℂ) *
        spectralFun hH.isHermitian (fun x => if 0 < x then ((x ^ w.re : ℝ) : ℂ) else 0) := by
    have hWval : (W : Matrix (Fin n) (Fin n) ℂ) =
        spectralFun hH.isHermitian (fun x =>
          if 0 < x then Complex.exp (((w.im : ℂ) * Complex.I) * (Real.log x : ℂ)) else 1) := rfl
    rw [hWval, spectralFun_mul]
    congr 1; ext x
    by_cases hx : 0 < x
    · simp only [cpowPos, hx, ↓reduceIte]
      rw [Real.rpow_def_of_pos hx, Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]
      congr 1
      have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      conv_lhs => rw [hw_eq]
      ring
    · simp [cpowPos, hx]
  rw [hfac, schattenNorm_unitary_mul q W, schattenNorm_spectralFun_rpow hH hw hq]

/-- Helper: if `w.re = 0`, all singular values of `spectralFun hH (fun x => cpowPos x w)` are `≤ 1`. -/
lemma singularValue_spectralFun_cpowPos_re_zero {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef)
    (w : ℂ) (hw : w.re = 0) (i : Fin n) :
    singularValue (spectralFun hH.isHermitian (fun x => cpowPos x w)) i ≤ 1 := by
  let W : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨spectralFun hH.isHermitian (fun x =>
        if 0 < x then Complex.exp (((w.im : ℂ) * Complex.I) * (Real.log x : ℂ)) else 1),
      spectralFun_mem_unitary hH.isHermitian _ (fun j => by
        by_cases hpos : 0 < hH.isHermitian.eigenvalues j
        · simp only [hpos, ↓reduceIte]
          exact cpowPos_conj_mul_self_imag _ hpos w.im
        · simp [hpos])⟩
  have hfac : spectralFun hH.isHermitian (fun x => cpowPos x w) =
      (W : Matrix (Fin n) (Fin n) ℂ) *
        spectralFun hH.isHermitian (fun x => if 0 < x then (1 : ℂ) else 0) := by
    have hWval : (W : Matrix (Fin n) (Fin n) ℂ) =
        spectralFun hH.isHermitian (fun x =>
          if 0 < x then Complex.exp (((w.im : ℂ) * Complex.I) * (Real.log x : ℂ)) else 1) := rfl
    rw [hWval, spectralFun_mul]
    congr 1; ext x
    by_cases hx : 0 < x
    · simp only [cpowPos, hx, ↓reduceIte, mul_one]
      congr 1
      have hw_eq : w = (w.im : ℂ) * Complex.I := by
        have := (Complex.re_add_im w).symm
        rw [hw, Complex.ofReal_zero, zero_add] at this
        exact this
      conv_lhs => rw [hw_eq]
    · simp [cpowPos, hx]
  rw [hfac, singularValue_unitary_mul W]
  set P := spectralFun hH.isHermitian (fun x => if 0 < x then (1 : ℂ) else 0)
  have hP2 : Pᴴ * P = P := by
    simp only [P, spectralFun_conjTranspose, spectralFun_mul]
    congr 1; ext x; split_ifs <;> simp
  unfold singularValue
  let c : Fin n → ℂ := fun j => if 0 < hH.isHermitian.eigenvalues j then (1 : ℂ) else 0
  have hchar : (Pᴴ * P).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (c j)) := by
    rw [hP2]
    unfold P spectralFun
    rw [charpoly_unitary_conj, Matrix.charpoly_diagonal]
  have hmem : ((Matrix.isHermitian_conjTranspose_mul_self P).eigenvalues i : ℂ) ∈
      (Pᴴ * P).charpoly.roots := by
    rw [(Matrix.isHermitian_conjTranspose_mul_self P).roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [hchar, Polynomial.roots_prod] at hmem
  · simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
      Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hmem
    obtain ⟨j, hj⟩ := hmem
    by_cases hpos : 0 < hH.isHermitian.eigenvalues j
    · simp only [c, hpos, ↓reduceIte] at hj
      have h1 : (Matrix.isHermitian_conjTranspose_mul_self P).eigenvalues i = 1 := by
        exact_mod_cast hj
      rw [h1, Real.sqrt_one]
    · simp only [c, hpos, ↓reduceIte] at hj
      have h0 : (Matrix.isHermitian_conjTranspose_mul_self P).eigenvalues i = 0 := by
        exact_mod_cast hj
      rw [h0, Real.sqrt_zero]; norm_num
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- Entry bound for a unitary matrix: `‖W a b‖ ≤ 1`. -/
lemma unitary_entry_norm_le_one (W : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    ‖(W : Matrix (Fin n) (Fin n) ℂ) a b‖ ≤ 1 := by
  have hsq : ‖(W : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2 ≤ 1 := by
    rw [← unitary_sum_norm_sq_row W a]
    exact Finset.single_le_sum (f := fun j => ‖(W : Matrix (Fin n) (Fin n) ℂ) a j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ b)
  nlinarith [norm_nonneg ((W : Matrix (Fin n) (Fin n) ℂ) a b)]

lemma unitary_star_entry_norm_le_one (W : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    ‖star (W : Matrix (Fin n) (Fin n) ℂ) a b‖ ≤ 1 := by
  have hstar_eq : ‖star (W : Matrix (Fin n) (Fin n) ℂ) a b‖ =
      ‖(W : Matrix (Fin n) (Fin n) ℂ) b a‖ := by
    simp
  rw [hstar_eq]
  exact unitary_entry_norm_le_one W b a

/-- **Theorem 3 (Hadamard Three-Lines Log-Convexity — all `n, m`, all `1 ≤ p₀ < p < p₁ < ∞`):**
If `C₀, C₁ ≥ 0` uniformly bound the `p₀` and `p₁` Schatten ratios on `M_n(ℂ)^m`, and
`1/p = (1 - θ)/p₀ + θ/p₁` with `θ ∈ (0, 1)`, then
`‖∑ k, A k‖_p ≤ C₀^(1 - θ) * C₁^θ * ‖∑ k, |A k|‖_p`. -/
theorem schattenNorm_hadamard_three_lines {m : ℕ}
    {p₀ p p₁ θ C₀ C₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₀p : p₀ < p) (hpp₁ : p < p₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hinterp : 1 / p = (1 - θ) / p₀ + θ / p₁)
    (hC0_nonneg : 0 ≤ C₀) (hC1_nonneg : 0 ≤ C₁)
    (hC0 : ∀ B : Fin m → Matrix (Fin n) (Fin n) ℂ,
      schattenNorm p₀ (∑ k : Fin m, B k) ≤ C₀ * schattenNorm p₀ (∑ k : Fin m, matrixAbs (B k)))
    (hC1 : ∀ B : Fin m → Matrix (Fin n) (Fin n) ℂ,
      schattenNorm p₁ (∑ k : Fin m, B k) ≤ C₁ * schattenNorm p₁ (∑ k : Fin m, matrixAbs (B k)))
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (∑ k : Fin m, A k) ≤
      C₀ ^ (1 - θ) * C₁ ^ θ * schattenNorm p (∑ k : Fin m, matrixAbs (A k)) := by
  have hp₀_pos : 0 < p₀ := by linarith
  have hp_pos : 0 < p := by linarith
  have hp₁_pos : 0 < p₁ := by linarith
  have hp₁_gt1 : 1 < p₁ := by linarith
  set S := ∑ k : Fin m, A k
  set H := ∑ k : Fin m, matrixAbs (A k)
  -- Trivial case: `‖S‖_p = 0`
  by_cases hS0 : schattenNorm p S = 0
  · rw [hS0]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hC0_nonneg _) (Real.rpow_nonneg hC1_nonneg _))
      (schattenNorm_nonneg p H)
  have hS_pos : 0 < schattenNorm p S := lt_of_le_of_ne (schattenNorm_nonneg p S) (Ne.symm hS0)
  have hH_psd : H.PosSemidef := by
    have h0 : (0 : Matrix (Fin n) (Fin n) ℂ).PosSemidef := Matrix.PosSemidef.zero
    change (∑ k : Fin m, matrixAbs (A k)).PosSemidef
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (matrixAbs_posSemidef (A a)).add ih
  -- Polar decompositions for each `A k` and for `S`
  let U : Fin m → Matrix.unitaryGroup (Fin n) ℂ :=
    fun k => (exists_unitary_mul_matrixAbs (A k)).choose
  have hU : ∀ k, A k = (U k : Matrix (Fin n) (Fin n) ℂ) * matrixAbs (A k) :=
    fun k => (exists_unitary_mul_matrixAbs (A k)).choose_spec
  obtain ⟨US, hUS⟩ := exists_unitary_mul_matrixAbs S
  -- Range projection and pseudoinverse square root of `H`
  let PH := spectralFun hH_psd.isHermitian (fun x => if 0 < x then 1 else 0)
  let H_inv_half := spectralFun hH_psd.isHermitian
    (fun x => if 0 < x then ((Real.sqrt x)⁻¹ : ℂ) else 0)
  let H_half := spectralFun hH_psd.isHermitian
    (fun x => if 0 < x then ((Real.sqrt x : ℝ) : ℂ) else 0)
  have hH_inv_half_herm : H_inv_half.IsHermitian := by
    convert spectralFun_isHermitian_ofReal hH_psd.isHermitian
      (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0) using 2
    ext x; split_ifs <;> simp
  have hH_half_mul_inv : H_half * H_inv_half = PH := by
    simp only [H_half, H_inv_half, PH, spectralFun_mul]
    congr 1; ext x
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte]
      have hne : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hx)
      exact mul_inv_cancel₀ hne
    · simp [hx]
  have hH_inv_mul_half : H_inv_half * H_half = PH := by
    simp only [H_half, H_inv_half, PH, spectralFun_mul]
    congr 1; ext x
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte]
      have hne : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hx)
      exact inv_mul_cancel₀ hne
    · simp [hx]
  have hH_inv_H_inv : H_inv_half * H * H_inv_half = PH := by
    conv_lhs => rw [← spectralFun_id hH_psd.isHermitian]
    simp only [H_inv_half, PH, spectralFun_mul]
    congr 1; ext x
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte]
      have hsq : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (le_of_lt hx)
      have hne : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hx)
      rw [← hsq]
      field_simp [hne]
    · simp [hx]
  let E : Fin m → Matrix (Fin n) (Fin n) ℂ :=
    fun k => H_inv_half * matrixAbs (A k) * H_inv_half
  have hE_psd : ∀ k, (E k).PosSemidef := fun k => by
    have := (matrixAbs_posSemidef (A k)).mul_mul_conjTranspose_same H_inv_half
    simpa [E, hH_inv_half_herm.eq, Matrix.mul_assoc] using this
  have hE_sum : ∑ k : Fin m, E k = PH := by
    have : ∑ k : Fin m, E k = H_inv_half * H * H_inv_half := by
      simp only [E, H, Finset.mul_sum, Finset.sum_mul]
    rw [this, hH_inv_H_inv]
  have hH_half_E_half : ∀ k, H_half * E k * H_half = matrixAbs (A k) := by
    intro k
    have hdom := rangeProj_mul_summand_eq (fun l => matrixAbs (A l))
      (fun l => matrixAbs_posSemidef (A l)) hH_psd k
    calc H_half * E k * H_half
        = (H_half * H_inv_half) * matrixAbs (A k) * (H_inv_half * H_half) := by
            simp only [E, Matrix.mul_assoc]
      _ = PH * matrixAbs (A k) * PH := by rw [hH_half_mul_inv, hH_inv_mul_half]
      _ = matrixAbs (A k) := by rw [hdom.1, hdom.2]
  -- Define the holomorphic interpolation family on the strip `0 ≤ Re(z) ≤ 1`
  let β : ℂ → ℂ := fun z => ((p : ℂ) / 2) * ((1 - z) / (p₀ : ℂ) + z / (p₁ : ℂ))
  let α : ℂ → ℂ := fun z => (p : ℂ) * (1 - ((1 - z) / (p₀ : ℂ) + z / (p₁ : ℂ)))
  let Hz : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun z => spectralFun hH_psd.isHermitian (fun x => cpowPos x (β z))
  let Sz : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun z => ∑ k : Fin m, (U k : Matrix (Fin n) (Fin n) ℂ) * Hz z * E k * Hz z
  let Gz : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun z => spectralFun (matrixAbs_isHermitian S) (fun x => cpowPos x (α z)) *
      star (US : Matrix (Fin n) (Fin n) ℂ)
  let Φ : ℂ → ℂ := fun z => Matrix.trace (Gz z * Sz z)
  -- (a) Holomorphicity: `Φ` is entire
  have hβ_diff : Differentiable ℂ β := by
    refine Differentiable.const_mul ?_ _
    exact ((differentiable_const 1).sub differentiable_id).div_const _ |>.add
      (differentiable_id.div_const _)
  have hα_diff : Differentiable ℂ α := by
    refine Differentiable.const_mul ?_ _
    exact (differentiable_const 1).sub
      (((differentiable_const 1).sub differentiable_id).div_const _ |>.add
        (differentiable_id.div_const _))
  have hHz_diff : ∀ a b : Fin n, Differentiable ℂ (fun z => Hz z a b) := by
    intro a b
    have hform : ∀ z, Hz z a b =
        ∑ i : Fin n, (hH_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a i *
          cpowPos (hH_psd.isHermitian.eigenvalues i) (β z) *
          star (hH_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i b := by
      intro z
      simp only [Hz, spectralFun, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hform]
    refine Differentiable.fun_sum fun i _ => ?_
    exact ((differentiable_const _).mul ((differentiable_cpowPos _).comp hβ_diff)).mul_const _
  have hGz_diff : ∀ a b : Fin n, Differentiable ℂ (fun z => Gz z a b) := by
    intro a b
    have hform : ∀ z, Gz z a b =
        ∑ c : Fin n,
          (∑ i : Fin n,
            ((matrixAbs_isHermitian S).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a i *
            cpowPos ((matrixAbs_isHermitian S).eigenvalues i) (α z) *
            star ((matrixAbs_isHermitian S).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i c) *
          star (US : Matrix (Fin n) (Fin n) ℂ) c b := by
      intro z
      simp only [Gz, spectralFun, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hform]
    refine Differentiable.fun_sum fun c _ => ?_
    refine Differentiable.mul_const ?_ _
    refine Differentiable.fun_sum fun i _ => ?_
    exact ((differentiable_const _).mul ((differentiable_cpowPos _).comp hα_diff)).mul_const _
  have hSz_diff : ∀ a b : Fin n, Differentiable ℂ (fun z => Sz z a b) := by
    intro a b
    have hform : ∀ z, Sz z a b =
        ∑ k : Fin m, ∑ e : Fin n, ∑ d : Fin n, ∑ c : Fin n,
          (U k : Matrix (Fin n) (Fin n) ℂ) a c * Hz z c d * E k d e * Hz z e b := by
      intro z
      simp only [Sz, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hform]
    refine Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun e _ =>
      Differentiable.fun_sum fun d _ => Differentiable.fun_sum fun c _ => ?_
    exact (((differentiable_const _).mul (hHz_diff c d)).mul_const _).mul (hHz_diff e b)
  have hΦ_diff : Differentiable ℂ Φ := by
    change Differentiable ℂ (fun z => ∑ a : Fin n, ∑ b : Fin n, Gz z a b * Sz z b a)
    exact Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ =>
      (hGz_diff a b).mul (hSz_diff b a)
  -- (b) Uniform boundedness on `verticalClosedStrip 0 1`
  have hcpow_bdd : ∀ (x : ℝ) (f : ℂ → ℂ) (lo hi : ℝ),
      (∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, lo ≤ (f z).re ∧ (f z).re ≤ hi) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖cpowPos x (f z)‖ ≤ M := by
    intro x f lo hi hf
    by_cases hx : 0 < x
    · refine ⟨max (x ^ lo) (x ^ hi), le_trans (Real.rpow_nonneg (le_of_lt hx) lo) (le_max_left _ _), ?_⟩
      intro z hz
      rw [norm_cpowPos, ite_eq_left hx]
      rcases le_total 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (hf z hz).2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (hf z hz).1).trans (le_max_left _ _)
    · exact ⟨0, le_refl 0, fun z _ => by rw [norm_cpowPos, ite_eq_right hx]⟩
  have hβ_re : ∀ z : ℂ, (β z).re = (p / 2) * ((1 - z.re) / p₀ + z.re / p₁) := by
    intro z
    have hβ' : β z = ((p / 2 : ℝ) : ℂ) * ((1 - z) / (p₀ : ℂ) + z / (p₁ : ℂ)) := by
      simp only [β]; push_cast; rfl
    rw [hβ']
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
  have hα_re : ∀ z : ℂ, (α z).re = p * (1 - ((1 - z.re) / p₀ + z.re / p₁)) := by
    intro z
    simp only [α, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.add_re, Complex.div_ofReal_re, Complex.one_re]
  have hβ_strip : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      p / (2 * p₁) ≤ (β z).re ∧ (β z).re ≤ p / (2 * p₀) := by
    intro z hz
    rw [hβ_re]
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hlo : 1 / p₁ ≤ (1 - z.re) / p₀ + z.re / p₁ := by
      have : (1 - z.re) / p₁ + z.re / p₁ = 1 / p₁ := by ring
      rw [← this]
      gcongr
      linarith
    have hhi : (1 - z.re) / p₀ + z.re / p₁ ≤ 1 / p₀ := by
      have : (1 - z.re) / p₀ + z.re / p₀ = 1 / p₀ := by ring
      rw [← this]
      gcongr
      linarith
    constructor
    · calc p / (2 * p₁) = (p / 2) * (1 / p₁) := by ring
        _ ≤ (p / 2) * ((1 - z.re) / p₀ + z.re / p₁) :=
            mul_le_mul_of_nonneg_left hlo (by linarith)
    · calc (p / 2) * ((1 - z.re) / p₀ + z.re / p₁)
          ≤ (p / 2) * (1 / p₀) := mul_le_mul_of_nonneg_left hhi (by linarith)
        _ = p / (2 * p₀) := by ring
  have hα_strip : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      p * (1 - 1 / p₀) ≤ (α z).re ∧ (α z).re ≤ p * (1 - 1 / p₁) := by
    intro z hz
    rw [hα_re]
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hlo : 1 / p₁ ≤ (1 - z.re) / p₀ + z.re / p₁ := by
      have : (1 - z.re) / p₁ + z.re / p₁ = 1 / p₁ := by ring
      rw [← this]; gcongr; linarith
    have hhi : (1 - z.re) / p₀ + z.re / p₁ ≤ 1 / p₀ := by
      have : (1 - z.re) / p₀ + z.re / p₀ = 1 / p₀ := by ring
      rw [← this]; gcongr; linarith
    constructor <;> nlinarith
  have hHz_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ∀ a b : Fin n,
      ‖Hz z a b‖ ≤ M := by
    have hi_bdd : ∀ i : Fin n, ∃ Mi : ℝ, 0 ≤ Mi ∧
        ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
          ‖cpowPos (hH_psd.isHermitian.eigenvalues i) (β z)‖ ≤ Mi :=
      fun i => hcpow_bdd _ β _ _ hβ_strip
    let M : ℝ := ∑ i : Fin n, (hi_bdd i).choose
    refine ⟨M, Finset.sum_nonneg fun i _ => (hi_bdd i).choose_spec.1, fun z hz a b => ?_⟩
    have hform : Hz z a b =
        ∑ i : Fin n, (hH_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a i *
          cpowPos (hH_psd.isHermitian.eigenvalues i) (β z) *
          star (hH_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i b := by
      simp only [Hz, spectralFun, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hform]
    calc ‖∑ i : Fin n, _‖
        ≤ ∑ i : Fin n,
            ‖(hH_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a i‖ *
            ‖cpowPos (hH_psd.isHermitian.eigenvalues i) (β z)‖ *
            ‖star (hH_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i b‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          simp only [norm_mul, le_refl]
      _ ≤ ∑ i : Fin n, 1 * (hi_bdd i).choose * 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := unitary_entry_norm_le_one hH_psd.isHermitian.eigenvectorUnitary a i
          have h2 := unitary_star_entry_norm_le_one hH_psd.isHermitian.eigenvectorUnitary i b
          have h3 := (hi_bdd i).choose_spec.2 z hz
          have h30 := (hi_bdd i).choose_spec.1
          exact mul_le_mul (mul_le_mul h1 h3 (norm_nonneg _) zero_le_one) h2
            (norm_nonneg _) (mul_nonneg zero_le_one h30)
      _ = M := by simp [M]
  have hGz_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ∀ a b : Fin n,
      ‖Gz z a b‖ ≤ M := by
    have hi_bdd : ∀ i : Fin n, ∃ Mi : ℝ, 0 ≤ Mi ∧
        ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
          ‖cpowPos ((matrixAbs_isHermitian S).eigenvalues i) (α z)‖ ≤ Mi :=
      fun i => hcpow_bdd _ α _ _ hα_strip
    let M : ℝ := (n : ℝ) * ∑ i : Fin n, (hi_bdd i).choose
    refine ⟨M, mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun i _ => (hi_bdd i).choose_spec.1),
      fun z hz a b => ?_⟩
    have hform : Gz z a b =
        ∑ c : Fin n,
          (∑ i : Fin n,
            ((matrixAbs_isHermitian S).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a i *
            cpowPos ((matrixAbs_isHermitian S).eigenvalues i) (α z) *
            star ((matrixAbs_isHermitian S).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i c) *
          star (US : Matrix (Fin n) (Fin n) ℂ) c b := by
      simp only [Gz, spectralFun, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hform]
    calc ‖∑ c : Fin n, _‖
        ≤ ∑ c : Fin n, (∑ i : Fin n, (hi_bdd i).choose) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          rw [norm_mul]
          have hUS_le := unitary_star_entry_norm_le_one US c b
          have hinner : ‖∑ i : Fin n,
              ((matrixAbs_isHermitian S).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a i *
              cpowPos ((matrixAbs_isHermitian S).eigenvalues i) (α z) *
              star ((matrixAbs_isHermitian S).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i c‖ ≤
              ∑ i : Fin n, (hi_bdd i).choose := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            simp only [norm_mul]
            have h1 := unitary_entry_norm_le_one (matrixAbs_isHermitian S).eigenvectorUnitary a i
            have h2 := unitary_star_entry_norm_le_one (matrixAbs_isHermitian S).eigenvectorUnitary i c
            have h3 := (hi_bdd i).choose_spec.2 z hz
            have h30 := (hi_bdd i).choose_spec.1
            have hstep := mul_le_mul (mul_le_mul h1 h3 (norm_nonneg _) zero_le_one) h2
              (norm_nonneg _) (mul_nonneg zero_le_one h30)
            simpa using hstep
          have hsum0 : 0 ≤ ∑ i : Fin n, (hi_bdd i).choose :=
            Finset.sum_nonneg fun i _ => (hi_bdd i).choose_spec.1
          have := mul_le_mul hinner hUS_le (norm_nonneg _) hsum0
          simpa using this
      _ = M := by simp [M]
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    obtain ⟨MH, hMH0, hMH⟩ := hHz_bdd
    obtain ⟨MG, hMG0, hMG⟩ := hGz_bdd
    let ME : ℝ := ∑ k : Fin m, ∑ e : Fin n, ∑ d : Fin n, ∑ c : Fin n, ‖E k d e‖
    refine ⟨(n : ℝ) ^ 2 * MG * (ME * MH ^ 2), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖Φ z‖ ≤ _
    have hSz_le : ∀ b a : Fin n, ‖Sz z b a‖ ≤ ME * MH ^ 2 := by
      intro b a
      have hform : Sz z b a =
          ∑ k : Fin m, ∑ e : Fin n, ∑ d : Fin n, ∑ c : Fin n,
            (U k : Matrix (Fin n) (Fin n) ℂ) b c * Hz z c d * E k d e * Hz z e a := by
        simp only [Sz, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [hform]
      calc ‖∑ k : Fin m, ∑ e : Fin n, ∑ d : Fin n, ∑ c : Fin n, _‖
          ≤ ∑ k : Fin m, ∑ e : Fin n, ∑ d : Fin n, ∑ c : Fin n,
              ‖E k d e‖ * MH ^ 2 := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
            simp only [norm_mul]
            have hUk := unitary_entry_norm_le_one (U k) b c
            have hcd := hMH z hz c d
            have hea := hMH z hz e a
            have h1 : ‖(U k : Matrix (Fin n) (Fin n) ℂ) b c‖ * ‖Hz z c d‖ ≤ MH := by
              have := mul_le_mul hUk hcd (norm_nonneg _) zero_le_one
              simpa using this
            have h2 : ‖(U k : Matrix (Fin n) (Fin n) ℂ) b c‖ * ‖Hz z c d‖ * ‖E k d e‖ ≤
                MH * ‖E k d e‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            calc ‖(U k : Matrix (Fin n) (Fin n) ℂ) b c‖ * ‖Hz z c d‖ * ‖E k d e‖ * ‖Hz z e a‖
                ≤ (MH * ‖E k d e‖) * MH :=
                  mul_le_mul h2 hea (norm_nonneg _) (mul_nonneg hMH0 (norm_nonneg _))
              _ = ‖E k d e‖ * MH ^ 2 := by ring
        _ = ME * MH ^ 2 := by
            simp only [ME, Finset.sum_mul]
    have hform : Φ z = ∑ a : Fin n, ∑ b : Fin n, Gz z a b * Sz z b a := rfl
    rw [hform]
    calc ‖∑ a : Fin n, ∑ b : Fin n, Gz z a b * Sz z b a‖
        ≤ ∑ a : Fin n, ∑ b : Fin n, MG * (ME * MH ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hMG z hz a b) (hSz_le b a) (norm_nonneg _) hMG0
      _ = (n : ℝ) ^ 2 * MG * (ME * MH ^ 2) := by
          simp [sq]; ring
  -- Helper for boundary lines: for any `z` with `Re(z) ∈ {0, 1}` and corresponding `q_end ≥ 1`, `C_end ≥ 0`
  have hboundary : ∀ (z : ℂ) (q_end C_end : ℝ),
      1 ≤ q_end →
      (β z).re = p / (2 * q_end) →
      (α z).re = p * (1 - 1 / q_end) →
      (∀ B : Fin m → Matrix (Fin n) (Fin n) ℂ,
        schattenNorm q_end (∑ k : Fin m, B k) ≤ C_end * schattenNorm q_end (∑ k : Fin m, matrixAbs (B k))) →
      ‖Φ z‖ ≤ C_end * (schattenNorm p H) ^ (p / q_end) *
        (schattenNorm p S) ^ (p * (1 - 1 / q_end)) := by
    intro z q_end C_end hq1 hβ_eq hα_eq hCq
    have hq_pos : 0 < q_end := by linarith
    -- Factor `Hz z = W * H_real = H_real * W` where `W` is unitary and `H_real` is PSD
    let W : Matrix.unitaryGroup (Fin n) ℂ :=
      ⟨spectralFun hH_psd.isHermitian (fun x =>
          if 0 < x then Complex.exp ((((β z).im : ℂ) * Complex.I) * (Real.log x : ℂ)) else 1),
        spectralFun_mem_unitary hH_psd.isHermitian _ (fun i => by
          by_cases hpos : 0 < hH_psd.isHermitian.eigenvalues i
          · simp only [hpos, ↓reduceIte]
            exact cpowPos_conj_mul_self_imag _ hpos (β z).im
          · simp [hpos])⟩
    let H_real := spectralFun hH_psd.isHermitian
      (fun x => if 0 < x then ((x ^ (p / (2 * q_end)) : ℝ) : ℂ) else 0)
    have hH_real_herm : H_real.IsHermitian := by
      convert spectralFun_isHermitian_ofReal hH_psd.isHermitian
        (fun x => if 0 < x then x ^ (p / (2 * q_end)) else 0) using 2
      ext x; split_ifs <;> simp
    have hHz_eq1 : Hz z = (W : Matrix (Fin n) (Fin n) ℂ) * H_real := by
      have hWval : (W : Matrix (Fin n) (Fin n) ℂ) =
          spectralFun hH_psd.isHermitian (fun x =>
            if 0 < x then Complex.exp ((((β z).im : ℂ) * Complex.I) * (Real.log x : ℂ)) else 1) := rfl
      rw [hWval]
      simp only [Hz, H_real, spectralFun_mul]
      congr 1; ext x
      by_cases hx : 0 < x
      · simp only [cpowPos, hx, ↓reduceIte]
        rw [Real.rpow_def_of_pos hx, Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]
        congr 1
        have hβz : β z = ((p / (2 * q_end) : ℝ) : ℂ) + ((β z).im : ℂ) * Complex.I := by
          rw [← hβ_eq]; exact (Complex.re_add_im (β z)).symm
        conv_lhs => rw [hβz]
        ring
      · simp [cpowPos, hx]
    have hHz_eq2 : Hz z = H_real * (W : Matrix (Fin n) (Fin n) ℂ) := by
      have hWval : (W : Matrix (Fin n) (Fin n) ℂ) =
          spectralFun hH_psd.isHermitian (fun x =>
            if 0 < x then Complex.exp ((((β z).im : ℂ) * Complex.I) * (Real.log x : ℂ)) else 1) := rfl
      rw [hWval]
      simp only [Hz, H_real, spectralFun_mul]
      congr 1; ext x
      by_cases hx : 0 < x
      · simp only [cpowPos, hx, ↓reduceIte]
        rw [Real.rpow_def_of_pos hx, Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]
        congr 1
        have hβz : β z = ((p / (2 * q_end) : ℝ) : ℂ) + ((β z).im : ℂ) * Complex.I := by
          rw [← hβ_eq]; exact (Complex.re_add_im (β z)).symm
        conv_lhs => rw [hβz]
        ring
      · simp [cpowPos, hx]
    let B : Fin m → Matrix (Fin n) (Fin n) ℂ :=
      fun k => (U k : Matrix (Fin n) (Fin n) ℂ) * Hz z * E k * Hz z
    have hB_abs : ∀ k, matrixAbs (B k) =
        star (W : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real) *
          (W : Matrix (Fin n) (Fin n) ℂ) := by
      intro k
      have hHEH_psd : (H_real * E k * H_real).PosSemidef := by
        have := (hE_psd k).mul_mul_conjTranspose_same H_real
        simpa [hH_real_herm.eq, Matrix.mul_assoc] using this
      have hRHS_psd : (star (W : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real) *
          (W : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
        have := hHEH_psd.mul_mul_conjTranspose_same (star (W : Matrix (Fin n) (Fin n) ℂ))
        simpa [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using this
      apply posSemidef_eq_of_sq_eq (matrixAbs_posSemidef (B k)) hRHS_psd
      rw [matrixAbs_mul_self]
      have hBk : B k = ((U k : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)) *
          (H_real * E k * H_real) * (W : Matrix (Fin n) (Fin n) ℂ) := by
        calc B k
            = (U k : Matrix (Fin n) (Fin n) ℂ) * ((W : Matrix (Fin n) (Fin n) ℂ) * H_real) *
                E k * (H_real * (W : Matrix (Fin n) (Fin n) ℂ)) := by
                simp only [B]; rw [← hHz_eq1, ← hHz_eq2]
          _ = ((U k : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)) *
                (H_real * E k * H_real) * (W : Matrix (Fin n) (Fin n) ℂ) := by
                simp only [Matrix.mul_assoc]
      -- Simplify `(B k)ᴴ * (B k)`
      let UW : Matrix.unitaryGroup (Fin n) ℂ := U k * W
      have hBk' : B k = (UW : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real) *
          (W : Matrix (Fin n) (Fin n) ℂ) := by
        simpa [UW, Submonoid.coe_mul] using hBk
      rw [hBk', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHEH_psd.isHermitian.eq,
        ← Matrix.star_eq_conjTranspose (W : Matrix (Fin n) (Fin n) ℂ),
        ← Matrix.star_eq_conjTranspose (UW : Matrix (Fin n) (Fin n) ℂ)]
      have hWWstar : (W : Matrix (Fin n) (Fin n) ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ) = 1 :=
        Unitary.coe_mul_star_self W
      calc star (W : Matrix (Fin n) (Fin n) ℂ) *
            ((H_real * E k * H_real) * star (UW : Matrix (Fin n) (Fin n) ℂ)) *
            ((UW : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real) *
              (W : Matrix (Fin n) (Fin n) ℂ))
          = star (W : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real) *
            (star (UW : Matrix (Fin n) (Fin n) ℂ) * (UW : Matrix (Fin n) (Fin n) ℂ)) *
            (H_real * E k * H_real) * (W : Matrix (Fin n) (Fin n) ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = star (W : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real) *
            (H_real * E k * H_real) * (W : Matrix (Fin n) (Fin n) ℂ) := by
              rw [Unitary.coe_star_mul_self, Matrix.mul_one]
        _ = star (W : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real) *
            ((W : Matrix (Fin n) (Fin n) ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ)) *
            (H_real * E k * H_real) * (W : Matrix (Fin n) (Fin n) ℂ) := by
              rw [hWWstar, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hsum_B_abs : ∑ k : Fin m, matrixAbs (B k) =
        star (W : Matrix (Fin n) (Fin n) ℂ) *
          spectralFun hH_psd.isHermitian (fun x => if 0 < x then ((x ^ (p / q_end) : ℝ) : ℂ) else 0) *
          (W : Matrix (Fin n) (Fin n) ℂ) := by
      have hH_real_sq : H_real * PH * H_real =
          spectralFun hH_psd.isHermitian (fun x => if 0 < x then ((x ^ (p / q_end) : ℝ) : ℂ) else 0) := by
        simp only [H_real, PH, spectralFun_mul]
        congr 1; ext x
        by_cases hx : 0 < x
        · simp only [hx, ↓reduceIte, mul_one]
          norm_cast
          rw [← Real.rpow_add hx]
          congr 1; ring
        · simp [hx]
      calc ∑ k : Fin m, matrixAbs (B k)
          = ∑ k : Fin m,
              star (W : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real) *
                (W : Matrix (Fin n) (Fin n) ℂ) := Finset.sum_congr rfl fun k _ => hB_abs k
        _ = (∑ k : Fin m, star (W : Matrix (Fin n) (Fin n) ℂ) * (H_real * E k * H_real)) *
              (W : Matrix (Fin n) (Fin n) ℂ) := by rw [Finset.sum_mul]
        _ = star (W : Matrix (Fin n) (Fin n) ℂ) * (∑ k : Fin m, H_real * E k * H_real) *
              (W : Matrix (Fin n) (Fin n) ℂ) := by rw [← Finset.mul_sum]
        _ = star (W : Matrix (Fin n) (Fin n) ℂ) * (H_real * (∑ k : Fin m, E k) * H_real) *
              (W : Matrix (Fin n) (Fin n) ℂ) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = star (W : Matrix (Fin n) (Fin n) ℂ) *
              spectralFun hH_psd.isHermitian (fun x => if 0 < x then ((x ^ (p / q_end) : ℝ) : ℂ) else 0) *
              (W : Matrix (Fin n) (Fin n) ℂ) := by rw [hE_sum, hH_real_sq]
    have hSz_norm : schattenNorm q_end (Sz z) ≤ C_end * (schattenNorm p H) ^ (p / q_end) := by
      have h1 := hCq B
      change schattenNorm q_end (Sz z) ≤ C_end * schattenNorm q_end (∑ k : Fin m, matrixAbs (B k)) at h1
      rw [hsum_B_abs] at h1
      have hWstar : star (W : Matrix (Fin n) (Fin n) ℂ) =
          ((star W : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
        Unitary.coe_star.symm
      rw [hWstar, schattenNorm_mul_unitary q_end _ W,
        schattenNorm_unitary_mul q_end (star W),
        schattenNorm_spectralFun_rpow hH_psd (div_pos hp_pos hq_pos) hq_pos] at h1
      have hmul_cancel : p / q_end * q_end = p := div_mul_cancel₀ p (ne_of_gt hq_pos)
      rwa [hmul_cancel] at h1
    -- Now apply Schatten Hölder to `Φ z = Tr(Gz z * Sz z)`
    rcases eq_or_lt_of_le hq1 with rfl | hq_gt1
    · -- Case `q_end = 1`
      have hα0 : (α z).re = 0 := by rw [hα_eq]; ring
      have hGz_sv : ∀ i : Fin n, singularValue (Gz z) i ≤ 1 := by
        intro i
        have hUSstar : star (US : Matrix (Fin n) (Fin n) ℂ) =
            ((star US : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
          Unitary.coe_star.symm
        simp only [Gz, hUSstar, singularValue_mul_unitary _ (star US)]
        exact singularValue_spectralFun_cpowPos_re_zero (matrixAbs_posSemidef S) (α z) hα0 i
      have htr := norm_trace_mul_le_op_mul_schattenOne (Gz z) (Sz z) zero_le_one hGz_sv
      rw [one_mul] at htr
      have hexp0 : p * (1 - 1 / (1 : ℝ)) = 0 := by ring
      rw [hexp0, Real.rpow_zero, mul_one]
      exact htr.trans hSz_norm
    · -- Case `1 < q_end`
      let r_conj : ℝ := q_end / (q_end - 1)
      have hr_conj : q_end.HolderConjugate r_conj := by
        rw [Real.holderConjugate_iff]
        refine ⟨hq_gt1, ?_⟩
        simp only [r_conj]
        field_simp [ne_of_gt hq_pos, ne_of_gt (sub_pos.mpr hq_gt1)]
        ring
      have hα_pos : 0 < (α z).re := by
        rw [hα_eq]
        have : 1 / q_end < 1 := (div_lt_one hq_pos).mpr hq_gt1
        nlinarith
      have hGz_norm : schattenNorm r_conj (Gz z) = (schattenNorm p S) ^ (p * (1 - 1 / q_end)) := by
        have hUSstar : star (US : Matrix (Fin n) (Fin n) ℂ) =
            ((star US : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
          Unitary.coe_star.symm
        simp only [Gz, hUSstar, schattenNorm_mul_unitary r_conj _ (star US)]
        rw [schattenNorm_spectralFun_cpowPos (matrixAbs_posSemidef S) (α z) hα_pos hr_conj.symm.pos,
          hα_eq]
        have hmul_p : p * (1 - 1 / q_end) * r_conj = p := by
          simp only [r_conj]
          field_simp [ne_of_gt hq_pos, ne_of_gt (sub_pos.mpr hq_gt1)]
        rw [hmul_p]
        -- `schattenNorm p (matrixAbs S) = schattenNorm p S`
        have hAbsS : schattenNorm p (matrixAbs S) = schattenNorm p S := by
          conv_rhs => rw [hUS]
          rw [schattenNorm_unitary_mul p US]
        rw [hAbsS]
      calc ‖Φ z‖
          ≤ schattenNorm r_conj (Gz z) * schattenNorm q_end (Sz z) :=
            norm_trace_mul_le_schattenHolder (Gz z) (Sz z) hr_conj
        _ ≤ (schattenNorm p S) ^ (p * (1 - 1 / q_end)) *
            (C_end * (schattenNorm p H) ^ (p / q_end)) := by
            rw [hGz_norm]
            exact mul_le_mul_of_nonneg_left hSz_norm (Real.rpow_nonneg (schattenNorm_nonneg p S) _)
        _ = C_end * (schattenNorm p H) ^ (p / q_end) *
            (schattenNorm p S) ^ (p * (1 - 1 / q_end)) := by ring
  -- (c) Left boundary `z.re = 0`
  have ha : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)},
      ‖Φ z‖ ≤ C₀ * (schattenNorm p H) ^ (p / p₀) * (schattenNorm p S) ^ (p * (1 - 1 / p₀)) := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    refine hboundary z p₀ C₀ hp₀ ?_ ?_ hC0
    · rw [hβ_re, hz]; ring
    · rw [hα_re, hz]; ring
  -- (d) Right boundary `z.re = 1`
  have hb : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)},
      ‖Φ z‖ ≤ C₁ * (schattenNorm p H) ^ (p / p₁) * (schattenNorm p S) ^ (p * (1 - 1 / p₁)) := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    refine hboundary z p₁ C₁ (le_of_lt hp₁_gt1) ?_ ?_ hC1
    · rw [hβ_re, hz]; ring
    · rw [hα_re, hz]; ring
  -- (e) Value at `z = (θ : ℂ)`: `‖Φ θ‖ = (schattenNorm p S) ^ p`
  have hΦ_theta : ‖Φ (θ : ℂ)‖ = (schattenNorm p S) ^ p := by
    have hβθ : β (θ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      simp only [β]
      have h1 : (1 - (θ : ℂ)) / (p₀ : ℂ) + (θ : ℂ) / (p₁ : ℂ) = (1 / p : ℝ) := by
        rw [hinterp]; push_cast; ring
      rw [h1]
      push_cast
      field_simp [ne_of_gt hp_pos]
    have hαθ : α (θ : ℂ) = ((p - 1 : ℝ) : ℂ) := by
      simp only [α]
      have h1 : (1 - (θ : ℂ)) / (p₀ : ℂ) + (θ : ℂ) / (p₁ : ℂ) = (1 / p : ℝ) := by
        rw [hinterp]; push_cast; ring
      rw [h1]
      push_cast
      field_simp [ne_of_gt hp_pos]
    have hHzθ : Hz (θ : ℂ) = H_half := by
      simp only [Hz, H_half, hβθ]
      congr 1; ext x
      rw [cpowPos_ofReal]
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, Real.sqrt_eq_rpow]
      · simp [hx]
    have hSzθ : Sz (θ : ℂ) = S := by
      simp only [Sz, hHzθ, S]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_assoc (U k : Matrix (Fin n) (Fin n) ℂ),
        Matrix.mul_assoc (U k : Matrix (Fin n) (Fin n) ℂ),
        hH_half_E_half k, ← hU k]
    have hGzSz : Gz (θ : ℂ) * Sz (θ : ℂ) =
        spectralFun (matrixAbs_isHermitian S) (fun x => if 0 < x then ((x ^ p : ℝ) : ℂ) else 0) := by
      rw [hSzθ]
      simp only [Gz, hαθ]
      conv_lhs => arg 2; rw [hUS]
      rw [Matrix.mul_assoc _ (star (US : Matrix (Fin n) (Fin n) ℂ)),
        ← Matrix.mul_assoc (star (US : Matrix (Fin n) (Fin n) ℂ)) (US : Matrix (Fin n) (Fin n) ℂ),
        Unitary.coe_star_mul_self, Matrix.one_mul]
      conv_lhs => arg 2; rw [← spectralFun_id (matrixAbs_isHermitian S)]
      rw [spectralFun_mul]
      congr 1; ext x
      rw [cpowPos_ofReal]
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte]
        norm_cast
        conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hx, Real.rpow_one]
      · simp [hx]
    have hΦ_eq : Φ (θ : ℂ) = ((schattenNorm p S ^ p : ℝ) : ℂ) := by
      simp only [Φ, hGzSz, trace_spectralFun]
      have hAbsS : schattenNorm p (matrixAbs S) = schattenNorm p S := by
        conv_rhs => rw [hUS]
        rw [schattenNorm_unitary_mul p US]
      rw [← hAbsS, schattenNorm_posSemidef (matrixAbs_posSemidef S) p,
        ← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
          Real.rpow_nonneg ((matrixAbs_posSemidef S).eigenvalues_nonneg i) p),
        one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpos : 0 < (matrixAbs_isHermitian S).eigenvalues i
      · simp [hpos]
      · have h0 : (matrixAbs_isHermitian S).eigenvalues i = 0 :=
          le_antisymm (not_lt.mp hpos) ((matrixAbs_posSemidef S).eigenvalues_nonneg i)
        simp [h0, Real.zero_rpow (ne_of_gt hp_pos)]
    rw [hΦ_eq, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (schattenNorm_nonneg p S) p)]
  -- (f) Apply Mathlib's Hadamard Three-Lines theorem on `verticalClosedStrip 0 1`
  have hθ_mem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Complex.ofReal_re, Set.mem_Icc]
    exact ⟨le_of_lt hθ0, le_of_lt hθ1⟩
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    Φ hθ_mem hΦ_diff.diffContOnCl hΦ_bdd ha hb
  simp only [Complex.ofReal_re] at hhad
  rw [hΦ_theta] at hhad
  -- Simplify the RHS of `hhad`
  have hH_nonneg : 0 ≤ schattenNorm p H := schattenNorm_nonneg p H
  have hS_nonneg : 0 ≤ schattenNorm p S := schattenNorm_nonneg p S
  have hRHS_eq :
      (C₀ * schattenNorm p H ^ (p / p₀) * schattenNorm p S ^ (p * (1 - 1 / p₀))) ^ (1 - θ) *
      (C₁ * schattenNorm p H ^ (p / p₁) * schattenNorm p S ^ (p * (1 - 1 / p₁))) ^ θ =
      C₀ ^ (1 - θ) * C₁ ^ θ * schattenNorm p H * schattenNorm p S ^ (p - 1) := by
    rw [Real.mul_rpow (mul_nonneg hC0_nonneg (Real.rpow_nonneg hH_nonneg _))
          (Real.rpow_nonneg hS_nonneg _),
        Real.mul_rpow hC0_nonneg (Real.rpow_nonneg hH_nonneg _),
        Real.mul_rpow (mul_nonneg hC1_nonneg (Real.rpow_nonneg hH_nonneg _))
          (Real.rpow_nonneg hS_nonneg _),
        Real.mul_rpow hC1_nonneg (Real.rpow_nonneg hH_nonneg _),
        ← Real.rpow_mul hH_nonneg, ← Real.rpow_mul hH_nonneg,
        ← Real.rpow_mul hS_nonneg, ← Real.rpow_mul hS_nonneg]
    have hH_comb : schattenNorm p H ^ (p / p₀ * (1 - θ)) * schattenNorm p H ^ (p / p₁ * θ) =
        schattenNorm p H := by
      have hexp : p / p₀ * (1 - θ) + p / p₁ * θ = 1 := by
        calc p / p₀ * (1 - θ) + p / p₁ * θ
            = p * ((1 - θ) / p₀ + θ / p₁) := by ring
          _ = p * (1 / p) := by rw [← hinterp]
          _ = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
      by_cases hH0 : schattenNorm p H = 0
      · rw [hH0, Real.zero_rpow (ne_of_gt (mul_pos (div_pos hp_pos hp₀_pos) (sub_pos.mpr hθ1))),
          zero_mul]
      · have hH_pos : 0 < schattenNorm p H := lt_of_le_of_ne hH_nonneg (Ne.symm hH0)
        rw [← Real.rpow_add hH_pos, hexp, Real.rpow_one]
    have hS_comb : schattenNorm p S ^ (p * (1 - 1 / p₀) * (1 - θ)) *
        schattenNorm p S ^ (p * (1 - 1 / p₁) * θ) = schattenNorm p S ^ (p - 1) := by
      rw [← Real.rpow_add hS_pos]
      congr 1
      calc p * (1 - 1 / p₀) * (1 - θ) + p * (1 - 1 / p₁) * θ
          = p - p * ((1 - θ) / p₀ + θ / p₁) := by ring
        _ = p - p * (1 / p) := by rw [← hinterp]
        _ = p - 1 := by rw [mul_one_div_cancel (ne_of_gt hp_pos)]
    calc C₀ ^ (1 - θ) * schattenNorm p H ^ (p / p₀ * (1 - θ)) *
            schattenNorm p S ^ (p * (1 - 1 / p₀) * (1 - θ)) *
          (C₁ ^ θ * schattenNorm p H ^ (p / p₁ * θ) *
            schattenNorm p S ^ (p * (1 - 1 / p₁) * θ))
        = C₀ ^ (1 - θ) * C₁ ^ θ *
            (schattenNorm p H ^ (p / p₀ * (1 - θ)) * schattenNorm p H ^ (p / p₁ * θ)) *
            (schattenNorm p S ^ (p * (1 - 1 / p₀) * (1 - θ)) *
              schattenNorm p S ^ (p * (1 - 1 / p₁) * θ)) := by ring
      _ = C₀ ^ (1 - θ) * C₁ ^ θ * schattenNorm p H * schattenNorm p S ^ (p - 1) := by
            rw [hH_comb, hS_comb]
  rw [hRHS_eq] at hhad
  -- Divide by `(schattenNorm p S) ^ (p - 1) > 0`
  have hSp_split : schattenNorm p S ^ p = schattenNorm p S * schattenNorm p S ^ (p - 1) := by
    conv_lhs => arg 2; rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hS_pos, Real.rpow_one]
  rw [hSp_split] at hhad
  exact le_of_mul_le_mul_right hhad (Real.rpow_pos_of_pos hS_pos (p - 1))

end HadamardThreeLines

/-! ### Section 5: Main Corollary (`mi20_global_hadamard_bound`) -/

/-- **Main Corollary (Theorem 7.1 — Global Hadamard Three-Lines Bound for All `p ∈ (1, 2)`):**
For every `n : ℕ`, every `m ≥ 1`, every `p ∈ (1, 2)`, and every
`A : Fin m → Matrix (Fin n) (Fin n) ℂ`,
`‖∑ k, A k‖_p ≤ ((1 + √m) / 2)^(1 - 1/p) * ‖∑ k, |A k|‖_p`. -/
theorem mi20_global_hadamard_bound {n m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (∑ k : Fin m, A k) ≤
      ((1 + Real.sqrt (m : ℝ)) / 2) ^ (1 - 1 / p) *
        schattenNorm p (∑ k : Fin m, matrixAbs (A k)) := by
  have hp_pos : 0 < p := by linarith
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hc_nonneg : 0 ≤ (1 + Real.sqrt (m : ℝ)) / 2 := by
    have := Real.sqrt_nonneg (m : ℝ)
    linarith
  let θ : ℝ := 2 - 2 / p
  have hθ0 : 0 < θ := by
    simp only [θ]
    have : 2 / p < 2 := (div_lt_iff₀ hp_pos).mpr (by linarith)
    linarith
  have hθ1 : θ < 1 := by
    simp only [θ]
    have : 1 < 2 / p := (lt_div_iff₀ hp_pos).mpr (by linarith)
    linarith
  have hinterp : 1 / p = (1 - θ) / 1 + θ / 2 := by
    simp only [θ]; ring
  have hmain := schattenNorm_hadamard_three_lines (le_refl 1) hp1 hp2 hθ0 hθ1 hinterp
    zero_le_one (Real.sqrt_nonneg _)
    (fun B => by rw [one_mul]; exact schattenNorm_one_sum_le B)
    (fun B => schattenNorm_two_sum_le hm B)
    A
  have hconst : (1 : ℝ) ^ (1 - θ) * (Real.sqrt ((1 + Real.sqrt (m : ℝ)) / 2)) ^ θ =
      ((1 + Real.sqrt (m : ℝ)) / 2) ^ (1 - 1 / p) := by
    rw [Real.one_rpow, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hc_nonneg]
    congr 1
    simp only [θ]; ring
  rwa [hconst] at hmain

/-! ### Section 6: Self-Adjoint Lee Ratio `≤ 1` and Non-Self-Adjoint Tree-Summand Identities -/

section SelfAdjointBarrierAndTreeSummands

variable {n : ℕ}

/-- For a Hermitian matrix `X`, `|X|` equals the spectral functional calculus of `x ↦ |x|`. -/
lemma matrixAbs_of_isHermitian {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    matrixAbs X = spectralFun hX (fun x => ((|x| : ℝ) : ℂ)) := by
  apply posSemidef_eq_of_sq_eq (matrixAbs_posSemidef X)
    (spectralFun_posSemidef hX (fun x => |x|) (fun _ => abs_nonneg _))
  rw [matrixAbs_mul_self, hX.eq, spectralFun_mul]
  have hsq : spectralFun hX (fun x => ((|x| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ)) =
      spectralFun hX (fun x => (x : ℂ) * (x : ℂ)) := by
    congr 1
    ext x
    norm_cast
    exact abs_mul_abs_self x
  rw [hsq, ← spectralFun_mul, spectralFun_id]

/-- For a Hermitian matrix `X`, `|X| - X` is positive semidefinite. -/
lemma matrixAbs_sub_self_posSemidef {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    (matrixAbs X - X).PosSemidef := by
  have hEq : matrixAbs X - X = spectralFun hX (fun x => ((|x| - x : ℝ) : ℂ)) := by
    rw [matrixAbs_of_isHermitian hX]
    conv_lhs => rhs; rw [← spectralFun_id hX]
    unfold spectralFun
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hEq]
  exact spectralFun_posSemidef hX (fun x => |x| - x) (fun i => sub_nonneg.mpr (le_abs_self _))

/-- For a Hermitian matrix `X`, `|X| + X` is positive semidefinite. -/
lemma matrixAbs_add_self_posSemidef {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    (matrixAbs X + X).PosSemidef := by
  have hEq : matrixAbs X + X = spectralFun hX (fun x => ((|x| + x : ℝ) : ℂ)) := by
    rw [matrixAbs_of_isHermitian hX]
    conv_lhs => rhs; rw [← spectralFun_id hX]
    unfold spectralFun
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hEq]
  exact spectralFun_posSemidef hX (fun x => |x| + x) (fun i => by linarith [neg_le_abs (hX.eigenvalues i)])

/-- For any matrix `A`, `‖|A|‖_p = ‖A‖_p`. -/
lemma schattenNorm_matrixAbs (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (matrixAbs A) = schattenNorm p A := by
  obtain ⟨U, hUA⟩ := exists_unitary_mul_matrixAbs A
  conv_rhs => rw [hUA]
  exact (schattenNorm_unitary_mul p U (matrixAbs A)).symm

/-- **Self-Adjoint Barrier Theorem:** Every tuple of Hermitian (self-adjoint) matrices
`A_1, ..., A_m ∈ M_n(ℂ)` has Schatten `p`-norm Lee ratio at most `1` for every `p ≥ 1`:
`‖∑ k, A k‖_p ≤ ‖∑ k, |A k|‖_p`. In particular, any attaining tuple with ratio strictly above `1`
must consist of non-self-adjoint operators. -/
theorem schattenNorm_sum_le_of_isHermitian {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ k : Fin m, (A k).IsHermitian) :
    schattenNorm p (∑ k : Fin m, A k) ≤
      schattenNorm p (∑ k : Fin m, matrixAbs (A k)) := by
  set S : Matrix (Fin n) (Fin n) ℂ := ∑ k : Fin m, A k
  set H : Matrix (Fin n) (Fin n) ℂ := ∑ k : Fin m, matrixAbs (A k)
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (hA k).eq
  have hH_psd : H.PosSemidef := by
    have hsum : ∀ s : Finset (Fin m), (∑ k ∈ s, matrixAbs (A k)).PosSemidef := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [Matrix.PosSemidef.zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact (matrixAbs_posSemidef (A a)).add ih
    exact hsum Finset.univ
  have hSub_psd : (H - S).PosSemidef := by
    have hEq : H - S = ∑ k : Fin m, (matrixAbs (A k) - A k) := by
      simp [H, S, Finset.sum_sub_distrib]
    rw [hEq]
    have hsum : ∀ s : Finset (Fin m), (∑ k ∈ s, (matrixAbs (A k) - A k)).PosSemidef := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [Matrix.PosSemidef.zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact (matrixAbs_sub_self_posSemidef (hA a)).add ih
    exact hsum Finset.univ
  have hAdd_psd : (H + S).PosSemidef := by
    have hEq : H + S = ∑ k : Fin m, (matrixAbs (A k) + A k) := by
      simp [H, S, Finset.sum_add_distrib]
    rw [hEq]
    have hsum : ∀ s : Finset (Fin m), (∑ k ∈ s, (matrixAbs (A k) + A k)).PosSemidef := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [Matrix.PosSemidef.zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact (matrixAbs_add_self_posSemidef (hA a)).add ih
    exact hsum Finset.univ
  -- Unitary change-of-basis matrix `W = U_S^* * U_H`
  set US : Matrix.unitaryGroup (Fin n) ℂ := hS.eigenvectorUnitary
  set UH : Matrix.unitaryGroup (Fin n) ℂ := hH_psd.isHermitian.eigenvectorUnitary
  set W : Matrix.unitaryGroup (Fin n) ℂ := star US * UH
  have hS_diag : star (US : Matrix (Fin n) (Fin n) ℂ) * S * (US : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun j => (hS.eigenvalues j : ℂ)) := by
    conv_lhs => arg 1; arg 2; rw [← spectralFun_id hS]
    unfold spectralFun
    simp only [US, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
  have hH_conj : star (US : Matrix (Fin n) (Fin n) ℂ) * H * (US : Matrix (Fin n) (Fin n) ℂ) =
      (W : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i => (hH_psd.isHermitian.eigenvalues i : ℂ)) *
        star (W : Matrix (Fin n) (Fin n) ℂ) := by
    conv_lhs => arg 1; arg 2; rw [← spectralFun_id hH_psd.isHermitian]
    unfold spectralFun
    have hW_coe : (W : Matrix (Fin n) (Fin n) ℂ) =
        star (US : Matrix (Fin n) (Fin n) ℂ) * (UH : Matrix (Fin n) (Fin n) ℂ) := rfl
    have hW_star : star (W : Matrix (Fin n) (Fin n) ℂ) =
        star (UH : Matrix (Fin n) (Fin n) ℂ) * (US : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hW_coe, star_mul, star_star]
    rw [hW_star, hW_coe]
    simp only [UH, Matrix.mul_assoc]
  -- Diagonal entry formula: `(U_S^* H U_S)_{j, j} = ∑ i, ‖W_{j, i}‖^2 * λ_i(H)`
  have hH_diag_re : ∀ j : Fin n,
      ((star (US : Matrix (Fin n) (Fin n) ℂ) * H * (US : Matrix (Fin n) (Fin n) ℂ)) j j).re =
        ∑ i : Fin n, ‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2 *
          hH_psd.isHermitian.eigenvalues i := by
    intro j
    rw [hH_conj, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : (W : Matrix (Fin n) (Fin n) ℂ) j i *
        (hH_psd.isHermitian.eigenvalues i : ℂ) *
        (starRingEnd ℂ) ((W : Matrix (Fin n) (Fin n) ℂ) j i) =
        ((‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2 *
          hH_psd.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      have h1 : (W : Matrix (Fin n) (Fin n) ℂ) j i *
          (starRingEnd ℂ) ((W : Matrix (Fin n) (Fin n) ℂ) j i) =
          ((‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (W : Matrix (Fin n) (Fin n) ℂ) j i *
            (hH_psd.isHermitian.eigenvalues i : ℂ) *
            (starRingEnd ℂ) ((W : Matrix (Fin n) (Fin n) ℂ) j i)
          = ((W : Matrix (Fin n) (Fin n) ℂ) j i *
              (starRingEnd ℂ) ((W : Matrix (Fin n) (Fin n) ℂ) j i)) *
              (hH_psd.isHermitian.eigenvalues i : ℂ) := by ring
        _ = ((‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2 : ℝ) : ℂ) *
              (hH_psd.isHermitian.eigenvalues i : ℂ) := by rw [h1]
        _ = _ := by push_cast; ring
    rw [Complex.star_def, hmul, Complex.ofReal_re]
  -- Pointwise eigenvalue domination: `|μ_j(S)| ≤ ∑ i, ‖W_{j, i}‖^2 * λ_i(H)`
  have hdom : ∀ j : Fin n,
      |hS.eigenvalues j| ≤
        ∑ i : Fin n, ‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2 *
          hH_psd.isHermitian.eigenvalues i := by
    intro j
    have hSub_conj : (star (US : Matrix (Fin n) (Fin n) ℂ) * (H - S) *
        (US : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose] using
        hSub_psd.conjTranspose_mul_mul_same (US : Matrix (Fin n) (Fin n) ℂ)
    have hAdd_conj : (star (US : Matrix (Fin n) (Fin n) ℂ) * (H + S) *
        (US : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose] using
        hAdd_psd.conjTranspose_mul_mul_same (US : Matrix (Fin n) (Fin n) ℂ)
    have hSub_jj : 0 ≤ ((star (US : Matrix (Fin n) (Fin n) ℂ) * (H - S) *
        (US : Matrix (Fin n) (Fin n) ℂ)) j j).re := by
      have h0 := hSub_conj.diag_nonneg (i := j)
      exact (RCLike.nonneg_iff.mp h0).1
    have hAdd_jj : 0 ≤ ((star (US : Matrix (Fin n) (Fin n) ℂ) * (H + S) *
        (US : Matrix (Fin n) (Fin n) ℂ)) j j).re := by
      have h0 := hAdd_conj.diag_nonneg (i := j)
      exact (RCLike.nonneg_iff.mp h0).1
    have hSub_split : star (US : Matrix (Fin n) (Fin n) ℂ) * (H - S) *
        (US : Matrix (Fin n) (Fin n) ℂ) =
        star (US : Matrix (Fin n) (Fin n) ℂ) * H * (US : Matrix (Fin n) (Fin n) ℂ) -
        star (US : Matrix (Fin n) (Fin n) ℂ) * S * (US : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hAdd_split : star (US : Matrix (Fin n) (Fin n) ℂ) * (H + S) *
        (US : Matrix (Fin n) (Fin n) ℂ) =
        star (US : Matrix (Fin n) (Fin n) ℂ) * H * (US : Matrix (Fin n) (Fin n) ℂ) +
        star (US : Matrix (Fin n) (Fin n) ℂ) * S * (US : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hSub_split, Matrix.sub_apply, Complex.sub_re, hH_diag_re j, hS_diag,
      Matrix.diagonal_apply_eq, Complex.ofReal_re] at hSub_jj
    rw [hAdd_split, Matrix.add_apply, Complex.add_re, hH_diag_re j, hS_diag,
      Matrix.diagonal_apply_eq, Complex.ofReal_re] at hAdd_jj
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Apply Jensen's inequality for `t ↦ t^p` (`p ≥ 1`) and sum over `j`
  have hp_pos : 0 < p := by linarith
  have hsum_le : ∑ j : Fin n, |hS.eigenvalues j| ^ p ≤
      ∑ i : Fin n, (hH_psd.isHermitian.eigenvalues i) ^ p := by
    calc ∑ j : Fin n, |hS.eigenvalues j| ^ p
        ≤ ∑ j : Fin n, (∑ i : Fin n, ‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2 *
            hH_psd.isHermitian.eigenvalues i) ^ p := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Real.rpow_le_rpow (abs_nonneg _) (hdom j) (le_of_lt hp_pos)
      _ ≤ ∑ j : Fin n, ∑ i : Fin n, ‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2 *
            (hH_psd.isHermitian.eigenvalues i) ^ p := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hjensen := (convexOn_rpow hp).map_sum_le
            (t := Finset.univ)
            (w := fun i : Fin n => ‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2)
            (p := fun i : Fin n => hH_psd.isHermitian.eigenvalues i)
            (fun i _ => sq_nonneg _)
            (unitary_sum_norm_sq_row W j)
            (fun i _ => hH_psd.eigenvalues_nonneg i)
          simpa [smul_eq_mul] using hjensen
      _ = ∑ i : Fin n, (∑ j : Fin n, ‖(W : Matrix (Fin n) (Fin n) ℂ) j i‖ ^ 2) *
            (hH_psd.isHermitian.eigenvalues i) ^ p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ i : Fin n, (hH_psd.isHermitian.eigenvalues i) ^ p := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [unitary_sum_norm_sq_col W i, one_mul]
  -- Conclude `‖S‖_p ≤ ‖H‖_p`
  rw [← schattenNorm_matrixAbs p S, matrixAbs_of_isHermitian hS,
    schattenNorm_spectralFun_of_nonneg hS (fun x => |x|) (fun _ => abs_nonneg _) p,
    schattenNorm_posSemidef hH_psd p]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) p)
    hsum_le (div_nonneg zero_le_one (le_of_lt hp_pos))


end SelfAdjointBarrierAndTreeSummands

/-! ### Section 7: Trace-Modulus `p = 1` Identity and Sharp `min(m, n)` Bounds -/

section MinDimBounds

/-- The Schatten `1`-norm equals the real part of the trace of the matrix modulus. -/
theorem schattenNorm_one_eq_trace_matrixAbs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 1 A = (Matrix.trace (matrixAbs A)).re := by
  rw [schattenNorm_one, trace_matrixAbs, Complex.re_sum]
  simp

/-- For positive semidefinite matrices `P` and `Q`, `(Tr(P * Q)).re ≥ 0`. -/
lemma trace_mul_posSemidef_re_nonneg {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (Matrix.trace (P * Q)).re := by
  let R := spectralFun hQ.isHermitian (fun x => (Real.sqrt x : ℂ))
  have hR_herm : R.IsHermitian := spectralFun_isHermitian_ofReal _ _
  have hR_sq : R * R = Q := by
    change spectralFun hQ.isHermitian (fun x => (Real.sqrt x : ℂ)) *
      spectralFun hQ.isHermitian (fun x => (Real.sqrt x : ℂ)) = Q
    rw [spectralFun_mul]
    have hdiag : spectralFun hQ.isHermitian (fun x => (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ)) =
        spectralFun hQ.isHermitian (fun x => (x : ℂ)) := by
      unfold spectralFun
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; norm_cast
        exact Real.mul_self_sqrt (hQ.eigenvalues_nonneg i)
      · simp [hij]
    rw [hdiag, spectralFun_id]
  have hRPR : (R * P * R).PosSemidef := by
    have hEq : R * P * R = Rᴴ * P * R := by rw [hR_herm.eq]
    rw [hEq]
    exact hP.conjTranspose_mul_mul_same R
  have htr : Matrix.trace (P * Q) = Matrix.trace (R * P * R) := by
    rw [← hR_sq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  rw [htr, trace_posSemidef_re hRPR]
  exact Finset.sum_nonneg fun i _ => hRPR.eigenvalues_nonneg i

/-- For a positive semidefinite matrix `B` with maximum eigenvalue `M` and any PSD `Q`,
`(Tr(B * Q)).re ≤ M * (Tr Q).re`. -/
lemma trace_mul_posSemidef_le_max_eig {n : ℕ} {B Q : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) (hQ : Q.PosSemidef) {M : ℝ}
    (hM : ∀ i : Fin n, hB.isHermitian.eigenvalues i ≤ M) :
    (Matrix.trace (B * Q)).re ≤ M * (Matrix.trace Q).re := by
  have hMB_psd : ((M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - B).PosSemidef := by
    have hEq : (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - B =
        spectralFun hB.isHermitian (fun x => ((M - x : ℝ) : ℂ)) := by
      conv_lhs =>
        rw [← spectralFun_id hB.isHermitian]
      unfold spectralFun
      have hd : Matrix.diagonal (fun _ : Fin n => (M : ℂ)) =
          (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have h1 : (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.diagonal (fun _ : Fin n => (M : ℂ)) *
            star (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          ← Unitary.coe_star, Unitary.coe_mul_star_self]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hEq]
    exact spectralFun_posSemidef hB.isHermitian (fun x => M - x) (fun i => by linarith [hM i])
  have hnonneg := trace_mul_posSemidef_re_nonneg hMB_psd hQ
  have hexp : Matrix.trace (((M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - B) * Q) =
      (M : ℂ) * Matrix.trace Q - Matrix.trace (B * Q) := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul]
  rw [hexp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hnonneg
  linarith

/-- Spectral-trace bound for `p = 2`: if `M` bounds all eigenvalues of `B := ∑ k, |A k|`,
then `‖∑ k, A k‖_2^2 ≤ M * (Tr B).re`. -/
lemma schattenNorm_two_sq_sum_le_max_eig_mul_trace {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) {M : ℝ}
    (hB_psd : (∑ k : Fin m, matrixAbs (A k)).PosSemidef)
    (hM : ∀ i : Fin n, hB_psd.isHermitian.eigenvalues i ≤ M) :
    (schattenNorm 2 (∑ k : Fin m, A k)) ^ 2 ≤
      M * (Matrix.trace (∑ k : Fin m, matrixAbs (A k))).re := by
  set S : Matrix (Fin n) (Fin n) ℂ := ∑ k : Fin m, A k
  set B : Matrix (Fin n) (Fin n) ℂ := ∑ k : Fin m, matrixAbs (A k)
  by_cases hS0 : schattenNorm 2 S = 0
  · rw [hS0, sq, zero_mul]
    by_cases hn : 0 < n
    · have hM0 : 0 ≤ M := le_trans (hB_psd.eigenvalues_nonneg ⟨0, hn⟩) (hM ⟨0, hn⟩)
      have htr0 : 0 ≤ (Matrix.trace B).re := by
        rw [trace_posSemidef_re hB_psd]
        exact Finset.sum_nonneg fun i _ => hB_psd.eigenvalues_nonneg i
      exact mul_nonneg hM0 htr0
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      simp [Matrix.trace]
  have hS_pos : 0 < schattenNorm 2 S :=
    lt_of_le_of_ne (schattenNorm_nonneg 2 S) (Ne.symm hS0)
  have hterm : ∀ k : Fin m,
      ∃ (X Y : Matrix (Fin n) (Fin n) ℂ),
        Matrix.trace (Sᴴ * A k) = Matrix.trace (X * Y) ∧
        (schattenNorm 2 X) ^ 2 = (Matrix.trace (S * matrixAbs (A k) * Sᴴ)).re ∧
        (schattenNorm 2 Y) ^ 2 = (Matrix.trace (matrixAbs (A k))).re := by
    intro k
    obtain ⟨U, hU⟩ := exists_unitary_mul_matrixAbs (A k)
    have hP_psd : (matrixAbs (A k)).PosSemidef := matrixAbs_posSemidef (A k)
    let R : Matrix (Fin n) (Fin n) ℂ :=
      spectralFun hP_psd.isHermitian (fun x => (Real.sqrt x : ℂ))
    have hR_herm : R.IsHermitian := spectralFun_isHermitian_ofReal _ _
    have hR_sq : R * R = matrixAbs (A k) := by
      change spectralFun hP_psd.isHermitian (fun x => (Real.sqrt x : ℂ)) *
        spectralFun hP_psd.isHermitian (fun x => (Real.sqrt x : ℂ)) = matrixAbs (A k)
      rw [spectralFun_mul]
      have hdiag : spectralFun hP_psd.isHermitian (fun x => (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ)) =
          spectralFun hP_psd.isHermitian (fun x => (x : ℂ)) := by
        unfold spectralFun
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq]; norm_cast
          exact Real.mul_self_sqrt (hP_psd.eigenvalues_nonneg i)
        · simp [hij]
      rw [hdiag, spectralFun_id]
    refine ⟨R * Sᴴ, (U : Matrix (Fin n) (Fin n) ℂ) * R, ?_, ?_, ?_⟩
    · calc Matrix.trace (Sᴴ * A k)
          = Matrix.trace (Sᴴ * ((U : Matrix (Fin n) (Fin n) ℂ) * (R * R))) := by
              rw [hU, ← hR_sq]
        _ = Matrix.trace ((R * Sᴴ) * ((U : Matrix (Fin n) (Fin n) ℂ) * R)) := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
              simp only [Matrix.mul_assoc]
    · have hmul : (R * Sᴴ)ᴴ * (R * Sᴴ) = S * matrixAbs (A k) * Sᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR_herm.eq]
        calc S * R * (R * Sᴴ)
            = S * (R * R) * Sᴴ := by simp only [Matrix.mul_assoc]
          _ = S * matrixAbs (A k) * Sᴴ := by rw [hR_sq]
      rw [schattenNorm_two_sq, hmul]
    · rw [schattenNorm_unitary_mul, schattenNorm_two_sq, hR_herm.eq, hR_sq]
  choose X Y htrXY hX2 hY2 using hterm
  have h22 : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have hbound : (schattenNorm 2 S) ^ 2 ≤
      ∑ k : Fin m, schattenNorm 2 (X k) * schattenNorm 2 (Y k) := by
    rw [schattenNorm_two_sq]
    have hsum : Matrix.trace (Sᴴ * S) = ∑ k : Fin m, Matrix.trace (X k * Y k) := by
      change Matrix.trace (Sᴴ * ∑ k : Fin m, A k) = _
      rw [Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun k _ => htrXY k
    rw [hsum, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc (Matrix.trace (X k * Y k)).re
        ≤ ‖Matrix.trace (X k * Y k)‖ := Complex.re_le_norm _
      _ ≤ schattenNorm 2 (X k) * schattenNorm 2 (Y k) :=
          norm_trace_mul_le_schattenHolder (X k) (Y k) h22
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
    (fun k => schattenNorm 2 (X k)) (fun k => schattenNorm 2 (Y k))
  have hsumX : ∑ k : Fin m, (schattenNorm 2 (X k)) ^ 2 = (Matrix.trace (B * (Sᴴ * S))).re := by
    simp_rw [hX2]
    rw [← Complex.re_sum]
    congr 1
    calc ∑ k : Fin m, Matrix.trace (S * matrixAbs (A k) * Sᴴ)
        = Matrix.trace (∑ k : Fin m, S * matrixAbs (A k) * Sᴴ) := (Matrix.trace_sum _ _).symm
      _ = Matrix.trace (S * B * Sᴴ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = Matrix.trace (B * (Sᴴ * S)) := by
          rw [Matrix.trace_mul_comm (S * B) Sᴴ, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Sᴴ * S) B]
  have hsumY : ∑ k : Fin m, (schattenNorm 2 (Y k)) ^ 2 = (Matrix.trace B).re := by
    simp_rw [hY2]
    rw [← Complex.re_sum, ← Matrix.trace_sum]
  have hX_le : ∑ k : Fin m, (schattenNorm 2 (X k)) ^ 2 ≤ M * (schattenNorm 2 S) ^ 2 := by
    rw [hsumX, schattenNorm_two_sq]
    exact trace_mul_posSemidef_le_max_eig hB_psd (Matrix.posSemidef_conjTranspose_mul_self S) hM
  have hle_sqrt : (schattenNorm 2 S) ^ 2 ≤
      Real.sqrt (M * (schattenNorm 2 S) ^ 2) * Real.sqrt (Matrix.trace B).re := by
    calc (schattenNorm 2 S) ^ 2
        ≤ ∑ k : Fin m, schattenNorm 2 (X k) * schattenNorm 2 (Y k) := hbound
      _ ≤ Real.sqrt (∑ k : Fin m, (schattenNorm 2 (X k)) ^ 2) *
          Real.sqrt (∑ k : Fin m, (schattenNorm 2 (Y k)) ^ 2) := hCS
      _ ≤ Real.sqrt (M * (schattenNorm 2 S) ^ 2) * Real.sqrt (Matrix.trace B).re := by
          rw [hsumY]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hX_le) (Real.sqrt_nonneg _)
  have hsumX_nonneg : 0 ≤ ∑ k : Fin m, (schattenNorm 2 (X k)) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hMS2_nonneg : 0 ≤ M * (schattenNorm 2 S) ^ 2 := le_trans hsumX_nonneg hX_le
  have htrB_nonneg : 0 ≤ (Matrix.trace B).re := by
    rw [← hsumY]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsq_both : ((schattenNorm 2 S) ^ 2) ^ 2 ≤
      (M * (schattenNorm 2 S) ^ 2) * (Matrix.trace B).re := by
    have h1 := mul_self_le_mul_self (sq_nonneg _) hle_sqrt
    have h2 : (Real.sqrt (M * (schattenNorm 2 S) ^ 2) * Real.sqrt (Matrix.trace B).re) *
        (Real.sqrt (M * (schattenNorm 2 S) ^ 2) * Real.sqrt (Matrix.trace B).re) =
        (M * (schattenNorm 2 S) ^ 2) * (Matrix.trace B).re := by
      calc _ = (Real.sqrt (M * (schattenNorm 2 S) ^ 2) * Real.sqrt (M * (schattenNorm 2 S) ^ 2)) *
              (Real.sqrt (Matrix.trace B).re * Real.sqrt (Matrix.trace B).re) := by ring
        _ = (M * (schattenNorm 2 S) ^ 2) * (Matrix.trace B).re := by
              rw [Real.mul_self_sqrt hMS2_nonneg, Real.mul_self_sqrt htrB_nonneg]
    rw [sq]
    linarith
  have hS2_pos : 0 < (schattenNorm 2 S) ^ 2 := sq_pos_of_pos hS_pos
  nlinarith

/-- **Exact `p = 2` Matrix-Order Bound (Zhang, Theorem 6.2 — all `n ≥ 1`, all `m`):**
`‖∑ k, A k‖_2 ≤ √((1 + √n) / 2) * ‖∑ k, |A k|‖_2`. -/
theorem schattenNorm_two_sum_le_dim {n m : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (∑ k : Fin m, A k) ≤
      Real.sqrt ((1 + Real.sqrt (n : ℝ)) / 2) * schattenNorm 2 (∑ k : Fin m, matrixAbs (A k)) := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrtn : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_pos
  have hc_nonneg : 0 ≤ (1 + Real.sqrt (n : ℝ)) / 2 := by linarith
  suffices hsq : (schattenNorm 2 (∑ k : Fin m, A k)) ^ 2 ≤
      ((1 + Real.sqrt (n : ℝ)) / 2) * (schattenNorm 2 (∑ k : Fin m, matrixAbs (A k))) ^ 2 by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (schattenNorm_nonneg 2 _), Real.sqrt_mul hc_nonneg,
      Real.sqrt_sq (schattenNorm_nonneg 2 _)] at h1
    exact h1
  set B : Matrix (Fin n) (Fin n) ℂ := ∑ k : Fin m, matrixAbs (A k)
  have hB_psd : B.PosSemidef := by
    have hsum : ∀ s : Finset (Fin m), (∑ k ∈ s, matrixAbs (A k)).PosSemidef := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [Matrix.PosSemidef.zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact (matrixAbs_posSemidef (A a)).add ih
    exact hsum Finset.univ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let lam : Fin n → ℝ := fun i => hB_psd.isHermitian.eigenvalues i
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ lam hne
  set M : ℝ := lam i₀
  have hspec := schattenNorm_two_sq_sum_le_max_eig_mul_trace A hB_psd (fun i => hi₀_max i (Finset.mem_univ i))
  have htrB : (Matrix.trace B).re = ∑ i : Fin n, lam i := trace_posSemidef_re hB_psd
  have hB2 : (schattenNorm 2 B) ^ 2 = ∑ i : Fin n, (lam i) ^ 2 := by
    rw [schattenNorm_posSemidef hB_psd 2]
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (lam i) ^ (2 : ℝ) :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hB_psd.eigenvalues_nonneg i) 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg]
    norm_num
  -- Now prove M * (∑ i, lam i) ≤ ((1 + √n) / 2) * (∑ i, (lam i)^2)
  refine le_trans hspec ?_
  rw [htrB, hB2]
  by_cases hn1 : n = 1
  · subst hn1
    have hi0 : i₀ = 0 := Subsingleton.elim i₀ 0
    subst hi0
    simp only [M, Fin.sum_univ_one]
    norm_num [sq]
  · have hn2 : 2 ≤ n := by omega
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hsqrtn_gt1 : 1 < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    let rest : Finset (Fin n) := Finset.univ.erase i₀
    have hcard : rest.card = n - 1 := by
      simp [rest, Finset.card_erase_of_mem]
    have hcard_real : (rest.card : ℝ) = (n : ℝ) - 1 := by
      rw [hcard, Nat.cast_sub hn]
      simp
    set S' : ℝ := ∑ i ∈ rest, lam i
    have htr_split : ∑ i : Fin n, lam i = M + S' := by
      rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₀)]
    have hsq_split : ∑ i : Fin n, (lam i) ^ 2 = M ^ 2 + ∑ i ∈ rest, (lam i) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => (lam i) ^ 2) (Finset.mem_univ i₀)]
    have hCS_rest : S' ^ 2 ≤ ((n : ℝ) - 1) * ∑ i ∈ rest, (lam i) ^ 2 := by
      have hS'_nonneg : 0 ≤ S' := Finset.sum_nonneg fun i _ => hB_psd.eigenvalues_nonneg i
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt rest (fun _ => (1 : ℝ)) lam
      have hones : ∑ _i ∈ rest, (1 : ℝ) ^ 2 = (n : ℝ) - 1 := by
        simp [hcard_real]
      have hS'_eq : ∑ i ∈ rest, (1 : ℝ) * lam i = S' := by simp [S']
      rw [hS'_eq, hones] at h1
      have hsq_le := mul_self_le_mul_self hS'_nonneg h1
      have hsum_nonneg : 0 ≤ ∑ i ∈ rest, (lam i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hrhs : (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (∑ i ∈ rest, (lam i) ^ 2)) *
          (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (∑ i ∈ rest, (lam i) ^ 2)) =
          ((n : ℝ) - 1) * ∑ i ∈ rest, (lam i) ^ 2 := by
        calc _ = (Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1)) *
                (Real.sqrt (∑ i ∈ rest, (lam i) ^ 2) * Real.sqrt (∑ i ∈ rest, (lam i) ^ 2)) := by ring
          _ = ((n : ℝ) - 1) * ∑ i ∈ rest, (lam i) ^ 2 := by
                rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hsum_nonneg]
      rw [sq]
      linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hsum_sq_ge : S' ^ 2 / ((n : ℝ) - 1) ≤ ∑ i ∈ rest, (lam i) ^ 2 :=
      (div_le_iff₀ hn1_pos).mpr (by linarith)
    have hsqrtn_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
    have hdiff_pos : 0 < Real.sqrt (n : ℝ) - 1 := by linarith
    have halg : ((1 + Real.sqrt (n : ℝ)) / 2) * (M ^ 2 + S' ^ 2 / ((n : ℝ) - 1)) - M * (M + S') =
        ((Real.sqrt (n : ℝ) - 1) / 2) * (M - S' / (Real.sqrt (n : ℝ) - 1)) ^ 2 := by
      have hfac : (n : ℝ) - 1 = (Real.sqrt (n : ℝ) - 1) * (Real.sqrt (n : ℝ) + 1) := by
        nlinarith [hsqrtn_sq]
      rw [hfac]
      have hne1 : Real.sqrt (n : ℝ) - 1 ≠ 0 := ne_of_gt hdiff_pos
      have hne2 : Real.sqrt (n : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    have hnonneg_sq : 0 ≤ ((Real.sqrt (n : ℝ) - 1) / 2) * (M - S' / (Real.sqrt (n : ℝ) - 1)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    rw [htr_split, hsq_split]
    have hstep1 : M * (M + S') ≤ ((1 + Real.sqrt (n : ℝ)) / 2) * (M ^ 2 + S' ^ 2 / ((n : ℝ) - 1)) := by
      linarith
    have hstep2 : ((1 + Real.sqrt (n : ℝ)) / 2) * (M ^ 2 + S' ^ 2 / ((n : ℝ) - 1)) ≤
        ((1 + Real.sqrt (n : ℝ)) / 2) * (M ^ 2 + ∑ i ∈ rest, (lam i) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
    exact le_trans hstep1 hstep2

/-- **Combined Sharp `p = 2` Bound (`n ≥ 1`, `m ≥ 1`):**
`‖∑ k, A k‖_2 ≤ √((1 + √(min m n)) / 2) * ‖∑ k, |A k|‖_2`. -/
theorem schattenNorm_two_sum_le_min {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm 2 (∑ k : Fin m, A k) ≤
      Real.sqrt ((1 + Real.sqrt ((min m n : ℕ) : ℝ)) / 2) *
        schattenNorm 2 (∑ k : Fin m, matrixAbs (A k)) := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
    exact schattenNorm_two_sum_le hm A
  · rw [min_eq_right hnm]
    exact schattenNorm_two_sum_le_dim hn A

/-- **Finite-Matrix Interpolation Bound with `min(m, n)` (Evidence Press Candidate, Corollary 2.4):**
For all `n ≥ 1`, `m ≥ 1`, `p ∈ (1, 2)`, and `A : Fin m → Matrix (Fin n) (Fin n) ℂ`,
`‖∑ k, A k‖_p ≤ ((1 + √(min m n)) / 2)^(1 - 1/p) * ‖∑ k, |A k|‖_p`. -/
theorem mi20_hadamard_bound_min {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (∑ k : Fin m, A k) ≤
      ((1 + Real.sqrt ((min m n : ℕ) : ℝ)) / 2) ^ (1 - 1 / p) *
        schattenNorm p (∑ k : Fin m, matrixAbs (A k)) := by
  have hp_pos : 0 < p := by linarith
  have hc_nonneg : 0 ≤ (1 + Real.sqrt ((min m n : ℕ) : ℝ)) / 2 := by
    have := Real.sqrt_nonneg ((min m n : ℕ) : ℝ)
    linarith
  let θ : ℝ := 2 - 2 / p
  have hθ0 : 0 < θ := by
    simp only [θ]
    have : 2 / p < 2 := (div_lt_iff₀ hp_pos).mpr (by linarith)
    linarith
  have hθ1 : θ < 1 := by
    simp only [θ]
    have : 1 < 2 / p := (lt_div_iff₀ hp_pos).mpr (by linarith)
    linarith
  have hinterp : 1 / p = (1 - θ) / 1 + θ / 2 := by
    simp only [θ]; ring
  have hmain := schattenNorm_hadamard_three_lines (le_refl 1) hp1 hp2 hθ0 hθ1 hinterp
    zero_le_one (Real.sqrt_nonneg _)
    (fun B => by rw [one_mul]; exact schattenNorm_one_sum_le B)
    (fun B => schattenNorm_two_sum_le_min hn hm B)
    A
  have hconst : (1 : ℝ) ^ (1 - θ) * (Real.sqrt ((1 + Real.sqrt ((min m n : ℕ) : ℝ)) / 2)) ^ θ =
      ((1 + Real.sqrt ((min m n : ℕ) : ℝ)) / 2) ^ (1 - 1 / p) := by
    rw [Real.one_rpow, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hc_nonneg]
    congr 1
    simp only [θ]; ring
  rwa [hconst] at hmain

end MinDimBounds

end NLA.MI20.Internal

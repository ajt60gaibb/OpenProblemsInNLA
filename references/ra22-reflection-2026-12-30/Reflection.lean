import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! RA-22: the new decoder-to-projection reduction.
The published numerical lower bound (Epperly–Webber, Theorem 3.3)
is not re-proved here. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace RA22
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n]

/-- Squared Frobenius norm, written using the real Gram matrix. -/
noncomputable def sqFrob (X : Matrix m n ℝ) : ℝ := Matrix.trace (Xᵀ * X)

theorem sqFrob_nonneg (X : Matrix m n ℝ) : 0 ≤ sqFrob X := by
  unfold sqFrob Matrix.trace
  apply Finset.sum_nonneg
  intro j _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.transpose_apply]
  exact mul_self_nonneg _

theorem sqFrob_left (U : Matrix m m ℝ) (X : Matrix m n ℝ)
    (hU : Uᵀ * U = 1) : sqFrob (U * X) = sqFrob X := by
  unfold sqFrob
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U X, hU, Matrix.one_mul]

theorem sqFrob_pair (X Z : Matrix m n ℝ) :
    sqFrob (X + Z) + sqFrob (X - Z) = 2 * (sqFrob X + sqFrob Z) := by
  unfold sqFrob
  rw [Matrix.transpose_add, Matrix.transpose_sub]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
  ring

/-- Reflection in the image of a self-adjoint idempotent. -/
def reflect (P : Matrix m m ℝ) : Matrix m m ℝ := P - (1 - P)

theorem reflect_transpose (P : Matrix m m ℝ) (hP : Pᵀ = P) :
    (reflect P)ᵀ = reflect P := by
  simp [reflect, hP]

theorem reflect_mul_self (P : Matrix m m ℝ) (hP : P * P = P) :
    reflect P * reflect P = 1 := by
  unfold reflect
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
  abel

theorem reflect_orthogonal (P : Matrix m m ℝ)
    (hPt : Pᵀ = P) (hPP : P * P = P) :
    (reflect P)ᵀ * reflect P = 1 := by
  rw [reflect_transpose P hPt, reflect_mul_self P hPP]

theorem reflected_sample (U P : Matrix m m ℝ) (C : Matrix m n ℝ)
    (Ω : Matrix n l ℝ) (hP : P * (C * Ω) = C * Ω) :
    (U * reflect P * C) * Ω = (U * C) * Ω := by
  simp only [Matrix.mul_assoc, reflect, Matrix.sub_mul, Matrix.one_mul, hP, sub_self, sub_zero]

theorem reflected_gram (U P : Matrix m m ℝ) (C : Matrix m n ℝ)
    (hU : Uᵀ * U = 1) (hPt : Pᵀ = P) (hPP : P * P = P) :
    (U * reflect P * C)ᵀ * (U * reflect P * C) = (U * C)ᵀ * (U * C) := by
  have hR : (U * reflect P)ᵀ * (U * reflect P) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U (reflect P), hU, Matrix.one_mul,
      reflect_orthogonal P hPt hPP]
  calc
    _ = Cᵀ * C := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((U * reflect P)ᵀ) (U * reflect P) C,
        hR, Matrix.one_mul]
    _ = _ := by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U C, hU, Matrix.one_mul]

/-- Pairing the two indistinguishable inputs gives the exact loss decomposition. -/
theorem paired_loss (U P : Matrix m m ℝ) (C B : Matrix m n ℝ)
    (hU : Uᵀ * U = 1) :
    sqFrob (U * C - B) + sqFrob (U * reflect P * C - B) =
      2 * (sqFrob (U * (P * C) - B) + sqFrob ((1 - P) * C)) := by
  let X := U * (P * C) - B
  let Z := U * ((1 - P) * C)
  have hp : U * C - B = X + Z := by
    dsimp [X, Z]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    abel
  have hm : U * reflect P * C - B = X - Z := by
    dsimp [X, Z, reflect]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hp, hm, sqFrob_pair]
  change 2 * (sqFrob X + sqFrob (U * ((1 - P) * C))) = _
  rw [sqFrob_left U _ hU]

/-- Concrete oracle: a decoder gets only the two products and the sketch. -/
def decode (D : Matrix n l ℝ → Matrix m l ℝ → Matrix n l ℝ → Matrix m n ℝ)
    (Ω : Matrix n l ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  D Ω (A * Ω) (Aᵀ * A * Ω)

theorem decoder_reflection (D : Matrix n l ℝ → Matrix m l ℝ → Matrix n l ℝ → Matrix m n ℝ)
    (Ω : Matrix n l ℝ) (U P : Matrix m m ℝ) (C : Matrix m n ℝ)
    (hU : Uᵀ * U = 1) (hPt : Pᵀ = P) (hPP : P * P = P)
    (hP : P * (C * Ω) = C * Ω) :
    2 * sqFrob ((1 - P) * C) ≤
      sqFrob (U * C - decode D Ω (U * C)) +
        sqFrob (U * reflect P * C - decode D Ω (U * reflect P * C)) := by
  have h := reflected_sample U P C Ω hP
  have hg := reflected_gram U P C hU hPt hPP
  have hd : decode D Ω (U * reflect P * C) = decode D Ω (U * C) := by
    unfold decode
    rw [h, hg]
  rw [hd, paired_loss U P C _ hU]
  linarith [sqFrob_nonneg (U * (P * C) - decode D Ω (U * C))]


/-- Averaging an indistinguishable pair under a measure-preserving involution.
Extended nonnegative integrals permit infinite decoder risk. -/
theorem averaged_pair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X → X) (hT : MeasurePreserving T μ μ)
    (f : X → ℝ≥0∞) (hf : Measurable f) (a : ℝ≥0∞)
    (hpair : ∀ x, 2 * a ≤ f x + f (T x)) :
    a ≤ ∫⁻ x, f x ∂μ := by
  have h : (∫⁻ _ : X, 2 * a ∂μ) ≤ ∫⁻ x, f x + f (T x) ∂μ :=
    lintegral_mono hpair
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left hf,
    hT.lintegral_comp hf, ← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h

/-- Averaging over an independent orientation and sketch and interchanging the
nonnegative integrals proves the worst-case bound without integrable-loss
assumptions. -/
theorem average_to_worst {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (μ : Measure X) (ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → S → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (a : S → ℝ≥0∞) (T : S → X → X)
    (hT : ∀ s, MeasurePreserving (T s) μ μ)
    (hpair : ∀ x s, 2 * a s ≤ f x s + f (T s x) s)
    (K : ℝ≥0∞) (hK : ∀ x, (∫⁻ s, f x s ∂ν) ≤ K) :
    (∫⁻ s, a s ∂ν) ≤ K := by
  calc
    _ ≤ ∫⁻ s, ∫⁻ x, f x s ∂μ ∂ν := by
      apply lintegral_mono
      intro s
      exact averaged_pair μ (T s) (hT s) (fun x => f x s)
        (hf.comp (measurable_id.prodMk measurable_const)) (a s) (fun x => hpair x s)
    _ = ∫⁻ x, ∫⁻ s, f x s ∂ν ∂μ :=
      (lintegral_lintegral_swap hf.aemeasurable).symm
    _ ≤ ∫⁻ _ : X, K ∂μ := lintegral_mono hK
    _ = K := by simp

/-- Fixed-matrix decoder-to-projection-risk lower bound for the concrete
two-pass oracle, with a right-invariant probability measure on the orthogonal
group and a sketch law independent of it.
P is chosen to be the orthogonal projector onto range(CΩ) in the application;
the weaker algebraic conditions in this theorem suffice for the bound.
The hypothesis on the joint loss states measurability explicitly. -/
theorem decoder_to_projection (C : Matrix m n ℝ)
    (D : Matrix n l ℝ → Matrix m l ℝ → Matrix n l ℝ → Matrix m n ℝ)
    [MeasurableSpace (Matrix.orthogonalGroup m ℝ)]
    [MeasurableMul (Matrix.orthogonalGroup m ℝ)]
    [MeasurableSpace (Matrix n l ℝ)]
    (μ : Measure (Matrix.orthogonalGroup m ℝ))
    (ν : Measure (Matrix n l ℝ))
    [IsProbabilityMeasure μ] [IsMulRightInvariant μ] [IsProbabilityMeasure ν]
    (P : Matrix n l ℝ → Matrix m m ℝ)
    (hPt : ∀ Ω, (P Ω)ᵀ = P Ω)
    (hPP : ∀ Ω, P Ω * P Ω = P Ω)
    (hP : ∀ Ω, P Ω * (C * Ω) = C * Ω)
    (hf : Measurable (fun w : Matrix.orthogonalGroup m ℝ × Matrix n l ℝ =>
      ENNReal.ofReal (sqFrob (w.1.val * C - decode D w.2 (w.1.val * C)))))
    (K : ℝ≥0∞)
    (hK : ∀ U : Matrix.orthogonalGroup m ℝ,
      (∫⁻ Ω, ENNReal.ofReal (sqFrob (U.val * C - decode D Ω (U.val * C))) ∂ν) ≤ K) :
    (∫⁻ Ω, ENNReal.ofReal (sqFrob ((1 - P Ω) * C)) ∂ν) ≤ K := by
  let R (Ω : Matrix n l ℝ) : Matrix.orthogonalGroup m ℝ :=
    ⟨reflect (P Ω), (Matrix.mem_orthogonalGroup_iff' m ℝ).mpr
      (reflect_orthogonal (P Ω) (hPt Ω) (hPP Ω))⟩
  let f (U : Matrix.orthogonalGroup m ℝ) (Ω : Matrix n l ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (sqFrob (U.val * C - decode D Ω (U.val * C)))
  let a (Ω : Matrix n l ℝ) := ENNReal.ofReal (sqFrob ((1 - P Ω) * C))
  apply average_to_worst μ ν f hf a (fun Ω U => U * R Ω)
    (fun Ω => measurePreserving_mul_right μ (R Ω)) _ K hK
  intro U Ω
  have hU : U.valᵀ * U.val = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.property
  have h := decoder_reflection D Ω U.val (P Ω) C hU (hPt Ω) (hPP Ω) (hP Ω)
  change 2 * ENNReal.ofReal (sqFrob ((1 - P Ω) * C)) ≤
    ENNReal.ofReal (sqFrob (U.val * C - decode D Ω (U.val * C))) +
      ENNReal.ofReal (sqFrob (U.val * reflect (P Ω) * C -
        decode D Ω (U.val * reflect (P Ω) * C)))
  calc
    _ = ENNReal.ofReal (2 * sqFrob ((1 - P Ω) * C)) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal h
    _ = _ := ENNReal.ofReal_add (sqFrob_nonneg _) (sqFrob_nonneg _)


/-- Rank is unchanged by an orthogonal left factor. -/
theorem rank_left (U : Matrix.orthogonalGroup m ℝ) (C : Matrix m n ℝ) :
    (U.val * C).rank = C.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right U.val C)
  have hU : U.valᵀ * U.val = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.property
  have h := Matrix.rank_mul_le_right U.valᵀ (U.val * C)
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul] at h
  exact h

/-- Squared error of best rank-at-most-q approximation, specified by its
infimum rather than a choice of singular vectors. -/
noncomputable def tailSq (q : ℕ) (C : Matrix m n ℝ) : ℝ≥0∞ :=
  ⨅ B : {B : Matrix m n ℝ // B.rank ≤ q}, ENNReal.ofReal (sqFrob (C - B.val))

theorem tailSq_left (q : ℕ) (U : Matrix.orthogonalGroup m ℝ) (C : Matrix m n ℝ) :
    tailSq q (U.val * C) = tailSq q C := by
  have hU : U.valᵀ * U.val = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.property
  have hU' : U.val * U.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff m ℝ).mp U.property
  let V : Matrix.orthogonalGroup m ℝ := ⟨U.valᵀ, (Matrix.mem_orthogonalGroup_iff' m ℝ).mpr
    (by rw [Matrix.transpose_transpose, hU'])⟩
  apply le_antisymm
  · apply le_iInf
    intro B
    have hr : (U.val * B.val).rank ≤ q := by rw [rank_left]; exact B.property
    refine (iInf_le _ ⟨U.val * B.val, hr⟩).trans_eq ?_
    change ENNReal.ofReal (sqFrob (U.val * C - U.val * B.val)) = _
    rw [← Matrix.mul_sub, sqFrob_left U.val _ hU]
  · apply le_iInf
    intro B
    have hr : (V.val * B.val).rank ≤ q := by rw [rank_left]; exact B.property
    refine (iInf_le _ ⟨V.val * B.val, hr⟩).trans_eq ?_
    change ENNReal.ofReal (sqFrob (C - U.valᵀ * B.val)) = _
    rw [← sqFrob_left U.val (C - U.valᵀ * B.val) hU, Matrix.mul_sub,
      ← Matrix.mul_assoc, hU', Matrix.one_mul]

/-- Normalized minimax reduction for the literal rank and Frobenius tail
denominator of RA-22. Any uniform bound K on the decoder risk is a bound on
the projection risk for each fixed C. Positivity and finiteness of the tail
are explicit hypotheses. This theorem can be combined with an independent
projection lower bound without claiming that bound has been formalized. -/
theorem normalized_minimax (q r : ℕ) (C : Matrix m n ℝ) (hCr : C.rank = r)
    (D : Matrix n l ℝ → Matrix m l ℝ → Matrix n l ℝ → Matrix m n ℝ)
    [MeasurableSpace (Matrix.orthogonalGroup m ℝ)]
    [MeasurableMul (Matrix.orthogonalGroup m ℝ)] [MeasurableSpace (Matrix n l ℝ)]
    (μ : Measure (Matrix.orthogonalGroup m ℝ))
    (ν : Measure (Matrix n l ℝ))
    [IsProbabilityMeasure μ] [IsMulRightInvariant μ] [IsProbabilityMeasure ν]
    (P : Matrix n l ℝ → Matrix m m ℝ)
    (hPt : ∀ Ω, (P Ω)ᵀ = P Ω)
    (hPP : ∀ Ω, P Ω * P Ω = P Ω)
    (hP : ∀ Ω, P Ω * (C * Ω) = C * Ω)
    (hf : Measurable (fun w : Matrix.orthogonalGroup m ℝ × Matrix n l ℝ =>
      ENNReal.ofReal (sqFrob (w.1.val * C - decode D w.2 (w.1.val * C)))))
    (h0 : tailSq q C ≠ 0) (hinf : tailSq q C ≠ ∞)
    (K : ℝ≥0∞)
    (hK : ∀ A : Matrix m n ℝ, A.rank = r →
       (∫⁻ Ω, ENNReal.ofReal (sqFrob (A - decode D Ω A)) ∂ν) / tailSq q A ≤ K) :
    (∫⁻ Ω, ENNReal.ofReal (sqFrob ((1 - P Ω) * C)) ∂ν) / tailSq q C ≤ K := by
  apply (ENNReal.div_le_iff h0 hinf).2
  apply decoder_to_projection C D μ ν P hPt hPP hP hf
  intro U
  have h := hK (U.val * C) (by rw [rank_left, hCr])
  rw [tailSq_left] at h
  exact (ENNReal.div_le_iff h0 hinf).1 h

/-- Taking the supremum gives the comparison of the two actual minimax
objectives. The sharp scalar lower bound for the projection objective is
Epperly–Webber Theorem 3.3, invoked separately in the written proof. -/
theorem minimax_comparison (q r : ℕ)
    (D : Matrix n l ℝ → Matrix m l ℝ → Matrix n l ℝ → Matrix m n ℝ)
    [MeasurableSpace (Matrix.orthogonalGroup m ℝ)]
    [MeasurableMul (Matrix.orthogonalGroup m ℝ)] [MeasurableSpace (Matrix n l ℝ)]
    (μ : Measure (Matrix.orthogonalGroup m ℝ))
    (ν : Measure (Matrix n l ℝ))
    [IsProbabilityMeasure μ] [IsMulRightInvariant μ] [IsProbabilityMeasure ν]
    (P : Matrix m n ℝ → Matrix n l ℝ → Matrix m m ℝ)
    (hPt : ∀ C Ω, (P C Ω)ᵀ = P C Ω)
    (hPP : ∀ C Ω, P C Ω * P C Ω = P C Ω)
    (hP : ∀ C Ω, P C Ω * (C * Ω) = C * Ω)
    (hf : ∀ C : Matrix m n ℝ, C.rank = r →
      Measurable (fun w : Matrix.orthogonalGroup m ℝ × Matrix n l ℝ =>
        ENNReal.ofReal (sqFrob (w.1.val * C - decode D w.2 (w.1.val * C)))))
    (h0 : ∀ C : Matrix m n ℝ, C.rank = r → tailSq q C ≠ 0)
    (hinf : ∀ C : Matrix m n ℝ, C.rank = r → tailSq q C ≠ ∞) :
    (⨆ C : {C : Matrix m n ℝ // C.rank = r},
      (∫⁻ Ω, ENNReal.ofReal (sqFrob ((1 - P C.val Ω) * C.val)) ∂ν) / tailSq q C.val) ≤
    (⨆ A : {A : Matrix m n ℝ // A.rank = r},
      (∫⁻ Ω, ENNReal.ofReal (sqFrob (A.val - decode D Ω A.val)) ∂ν) / tailSq q A.val) := by
  apply iSup_le
  intro C
  apply normalized_minimax q r C.val C.property D μ ν (P C.val)
    (hPt C.val) (hPP C.val) (hP C.val) (hf C.val C.property)
    (h0 C.val C.property) (hinf C.val C.property)
  intro A hA
  exact le_iSup (fun A : {A : Matrix m n ℝ // A.rank = r} =>
    (∫⁻ Ω, ENNReal.ofReal (sqFrob (A.val - decode D Ω A.val)) ∂ν) / tailSq q A.val) ⟨A, hA⟩

#print axioms decoder_reflection
#print axioms averaged_pair
#print axioms average_to_worst
#print axioms decoder_to_projection
#print axioms rank_left
#print axioms tailSq_left
#print axioms normalized_minimax
#print axioms minimax_comparison
end RA22

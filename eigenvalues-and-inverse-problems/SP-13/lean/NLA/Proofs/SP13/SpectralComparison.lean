import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Spectral counting comparison from a quadratic form bound on a subspace. -/

open Matrix Module
open scoped BigOperators InnerProductSpace Matrix

namespace NLA.Proofs.SP13

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Euc" => EuclideanSpace ℂ (Fin n)

/-- The real quadratic form of a complex matrix on complex Euclidean space. -/
noncomputable def realQuadratic (A : Mat) (x : Euc) : ℝ :=
  (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re

private theorem eigenvectorBasis_repr_map {A : Mat} (hA : A.IsHermitian)
    (x : Euc) (i : Fin n) :
    hA.eigenvectorBasis.repr (Matrix.toEuclideanLin A x) i =
      ((hA.eigenvalues i : ℝ) : ℂ) * hA.eigenvectorBasis.repr x i := by
  simp only [Matrix.IsHermitian.eigenvectorBasis, Matrix.IsHermitian.eigenvalues,
    Matrix.IsHermitian.eigenvalues₀]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis_apply_self_apply
    finrank_euclideanSpace x _

theorem realQuadratic_eq_sum {A : Mat} (hA : A.IsHermitian) (x : Euc) :
    realQuadratic A x = ∑ i, hA.eigenvalues i * ‖hA.eigenvectorBasis.repr x i‖ ^ 2 := by
  unfold realQuadratic
  rw [← hA.eigenvectorBasis.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eigenvectorBasis_repr_map hA, Pi.star_apply, mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sq_norm]
  simp only [Complex.ofReal_re]

theorem sum_eigenvectorBasis_sq {A : Mat} (hA : A.IsHermitian) (x : Euc) :
    ∑ i, ‖hA.eigenvectorBasis.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← PiLp.norm_sq_eq_of_L2, hA.eigenvectorBasis.repr.norm_map]

/-- The vectors whose coordinates at indices in `s` vanish. -/
noncomputable def vanishingCoordinates (b : OrthonormalBasis (Fin n) ℂ Euc)
    (s : Finset (Fin n)) : Submodule ℂ Euc :=
  LinearMap.ker (LinearMap.pi fun i : s =>
    (LinearMap.proj (i : Fin n)).comp ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap.comp
      b.repr.toLinearEquiv.toLinearMap))

theorem mem_vanishingCoordinates_iff (b : OrthonormalBasis (Fin n) ℂ Euc)
    (s : Finset (Fin n)) (x : Euc) :
    x ∈ vanishingCoordinates b s ↔ ∀ i ∈ s, b.repr x i = 0 := by
  rw [vanishingCoordinates, LinearMap.mem_ker]
  change (fun i : s => b.repr x i) = 0 ↔ _
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.property

theorem dimension_le_card_add_finrank_vanishingCoordinates
    (b : OrthonormalBasis (Fin n) ℂ Euc) (s : Finset (Fin n)) :
    n ≤ s.card + Module.finrank ℂ (vanishingCoordinates b s) := by
  let T : Euc →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun i : s =>
    (LinearMap.proj (i : Fin n)).comp ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap.comp
      b.repr.toLinearEquiv.toLinearMap)
  change _ ≤ _ + Module.finrank ℂ (LinearMap.ker T)
  have hr := T.finrank_range_add_finrank_ker
  have hc := T.range.finrank_le
  simp at hr hc
  omega

theorem realQuadratic_le_on_vanishingAbove {A : Mat} (hA : A.IsHermitian)
    {t : ℝ} {x : Euc}
    (hx : x ∈ vanishingCoordinates hA.eigenvectorBasis
      (Finset.univ.filter (fun i => t < hA.eigenvalues i))) :
    realQuadratic A x ≤ t * ‖x‖ ^ 2 := by
  rw [realQuadratic_eq_sum hA, ← sum_eigenvectorBasis_sq hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : t < hA.eigenvalues i
  · rw [(mem_vanishingCoordinates_iff _ _ _).mp hx i (by simp [hi])]
    simp
  · exact mul_le_mul_of_nonneg_right (not_lt.mp hi) (sq_nonneg _)

theorem lt_realQuadratic_on_vanishingBelow {A : Mat} (hA : A.IsHermitian)
    {t : ℝ} {x : Euc} (hne : x ≠ 0)
    (hx : x ∈ vanishingCoordinates hA.eigenvectorBasis
      (Finset.univ.filter (fun i => hA.eigenvalues i ≤ t))) :
    t * ‖x‖ ^ 2 < realQuadratic A x := by
  rw [realQuadratic_eq_sum hA, ← sum_eigenvectorBasis_sq hA, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : hA.eigenvalues i ≤ t
    · rw [(mem_vanishingCoordinates_iff _ _ _).mp hx i (by simp [hi])]
      simp
    · exact mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp hi)) (sq_nonneg _)
  · have hex : ∃ i, hA.eigenvectorBasis.repr x i ≠ 0 := by
      by_contra! h
      apply hne
      apply hA.eigenvectorBasis.repr.injective
      ext i
      simpa using h i
    obtain ⟨i, hi⟩ := hex
    have hlt : t < hA.eigenvalues i := by
      by_contra! hge
      exact hi ((mem_vanishingCoordinates_iff _ _ _).mp hx i (by simp [hge]))
    exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩

/-- Number of eigenvalues strictly greater than a real threshold. -/
noncomputable def aboveCount {A : Mat} (hA : A.IsHermitian) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => t < hA.eigenvalues i)).card

/-- A quadratic form bound outside a subspace of codimension `r` changes
the upper spectral count by at most `r` after shifting the threshold. -/
theorem aboveCount_le_add_of_subspace {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t s : ℝ} (W : Submodule ℂ Euc)
    (hW : ∀ x ∈ W, realQuadratic A x ≤ realQuadratic B x + s * ‖x‖ ^ 2) :
    aboveCount hA (t + s) ≤ aboveCount hB t + (n - Module.finrank ℂ W) := by
  classical
  let u := Finset.univ.filter (fun i => hA.eigenvalues i ≤ t + s)
  let v := Finset.univ.filter (fun i => t < hB.eigenvalues i)
  let U := vanishingCoordinates hA.eigenvectorBasis u
  let V := vanishingCoordinates hB.eigenvectorBasis v
  have hu : n ≤ u.card + Module.finrank ℂ U :=
    dimension_le_card_add_finrank_vanishingCoordinates _ _
  have hv : n ≤ aboveCount hB t + Module.finrank ℂ V :=
    dimension_le_card_add_finrank_vanishingCoordinates _ _
  have huc : u.card + aboveCount hA (t + s) = n := by
    simpa only [u, aboveCount, not_le, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i => hA.eigenvalues i ≤ t + s)
  have hbot : (U ⊓ V) ⊓ W = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    by_contra hne
    have hnz : x ≠ 0 := by simpa only [Submodule.mem_bot] using hne
    have h1 := lt_realQuadratic_on_vanishingBelow hA hnz hx.1.1
    have h2 := realQuadratic_le_on_vanishingAbove hB hx.1.2
    have h3 := hW x hx.2
    linarith
  have hi := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hj := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) W
  rw [hbot, finrank_bot, add_zero] at hj
  have h1 := (U ⊔ V).finrank_le
  have h2 := ((U ⊓ V) ⊔ W).finrank_le
  have h3 := W.finrank_le
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h1 h2 h3
  omega

#print axioms aboveCount_le_add_of_subspace

end NLA.Proofs.SP13

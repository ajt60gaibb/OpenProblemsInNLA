import NLA.Proofs.SP13.FinitePerturbation
import NLA.Proofs.SP13.Quantiles

/-! Sorted real spectra of the Hermitian comparison matrices. -/

open Matrix Module
open scoped BigOperators Matrix

namespace NLA.Proofs.SP13

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The eigenvalues with multiplicities, in descending order. -/
noncomputable def orderedSpectrum {A : Mat} (hA : A.IsHermitian) (i : Fin n) : ℝ :=
  hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

theorem orderedSpectrum_antitone {A : Mat} (hA : A.IsHermitian) :
    Antitone (orderedSpectrum hA) := by
  intro i j hij
  apply hA.eigenvalues₀_antitone
  simpa using hij

private noncomputable def spectrumReindex (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem eigenvalues_spectrumReindex {A : Mat} (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvalues (spectrumReindex n i) = orderedSpectrum hA i := by
  have h := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) :
    Fin (Fintype.card (Fin n)) ≃ Fin n).symm_apply_apply (Fin.cast (Fintype.card_fin n).symm i)
  exact congrArg hA.eigenvalues₀ h

theorem greaterCount_orderedSpectrum {A : Mat} (hA : A.IsHermitian) (t : ℝ) :
    greaterCount (orderedSpectrum hA) t = aboveCount hA t := by
  classical
  have h := (spectrumReindex n).sum_comp
    (fun i : Fin n => if t < hA.eigenvalues i then (1 : ℕ) else 0)
  simpa only [eigenvalues_spectrumReindex hA, greaterCount, aboveCount, Finset.card_filter] using h

/-- Testing the ordered Hermitian list gives exactly the sum over the
characteristic roots with multiplicity. -/
theorem sum_orderedSpectrum_eq_roots {A : Mat} (hA : A.IsHermitian) (F : ℂ → ℂ) :
    (∑ i, F (orderedSpectrum hA i : ℂ)) = (A.charpoly.roots.map F).sum := by
  have h := (spectrumReindex n).sum_comp (fun i : Fin n => F (hA.eigenvalues i : ℂ))
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  change (∑ i, F (orderedSpectrum hA i : ℂ)) = ∑ i, F (hA.eigenvalues i : ℂ)
  simpa only [eigenvalues_spectrumReindex hA] using h

theorem charpoly_unitary_conj (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Mat) :
    (((U : Mat)ᴴ * A * (U : Mat)) : Mat).charpoly = A.charpoly := by
  have hU : (U : Mat) * (U : Mat)ᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem isHermitian_unitary_conj (U : Matrix.unitaryGroup (Fin n) ℂ) {A : Mat}
    (hA : A.IsHermitian) : ((U : Mat)ᴴ * A * (U : Mat)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA, Matrix.mul_assoc]

theorem sum_realDiagonal_orderedSpectrum (T : Mat) (F : ℂ → ℂ) :
    (∑ i, F (orderedSpectrum (isHermitian_realDiagonal T) i : ℂ)) =
      ∑ i, F ((T i i).re : ℂ) := by
  rw [sum_orderedSpectrum_eq_roots, realDiagonal, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp [List.sum_ofFn, Function.comp_def]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- Quantitative comparison of the clipped real Schur spectrum and the
clipped Hermitian spectrum, with the simultaneous imaginary trace bound. -/
theorem clipped_schur_spectra_bound (U : Matrix.unitaryGroup (Fin n) ℂ) (H E : Mat)
    (hH : H.IsHermitian) {T : Mat} (hT : T = (U : Mat)ᴴ * (H + E) * (U : Mat))
    (htri : T.IsUpperTriangular) {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) :
    let a := orderedSpectrum (isHermitian_realDiagonal T)
    let b := orderedSpectrum (isHermitian_unitary_conj U hH)
    (∑ i, |clip M (a i) - clip M (b i)|) ≤ (n : ℝ) * (4 * t) +
      4 * M * ((1 + 2 / Real.log 2) * t⁻¹ * NLA.Statements.SP13.NuclearNorm E) ∧
    (∑ i, |(T i i).im|) ≤ NLA.Statements.SP13.NuclearNorm E := by
  dsimp only
  obtain ⟨W, hcodim, hquad, hIm⟩ := schur_good_subspace U H E hH hT htri ht
  refine ⟨?_, hIm⟩
  let hA := isHermitian_realDiagonal T
  let hB := isHermitian_unitary_conj U hH
  let r := n - finrank ℂ W
  have hAB (u : ℝ) : greaterCount (orderedSpectrum hA) (u + 4 * t) ≤
      greaterCount (orderedSpectrum hB) u + r := by
    rw [greaterCount_orderedSpectrum, greaterCount_orderedSpectrum]
    apply aboveCount_le_add_of_subspace hA hB W
    intro x hx
    linarith only [(abs_le.mp (hquad x hx)).2]
  have hBA (u : ℝ) : greaterCount (orderedSpectrum hB) (u + 4 * t) ≤
      greaterCount (orderedSpectrum hA) u + r := by
    rw [greaterCount_orderedSpectrum, greaterCount_orderedSpectrum]
    apply aboveCount_le_add_of_subspace hB hA W
    intro x hx
    linarith only [(abs_le.mp (hquad x hx)).1]
  calc
    _ ≤ (n : ℝ) * (4 * t) + 4 * M * r :=
      sum_abs_clip_sub_le _ _ (orderedSpectrum_antitone _) (orderedSpectrum_antitone _)
        (by positivity) hM (Nat.sub_le _ _) hAB hBA
    _ ≤ _ := by gcongr

#print axioms clipped_schur_spectra_bound

end NLA.Proofs.SP13

import NLA.Proofs.SP13.SpectralLists
import NLA.Proofs.SP13.ContinuousTests

/-! Full trace-small Hermitian spectral distribution transfer. -/

open Filter Matrix
open scoped BigOperators Matrix Topology

namespace NLA.Proofs.SP13

open NLA.Statements.SP13

private theorem tendsto_meanDistance_of_product_bound (d ξ : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hξ : Tendsto ξ atTop (𝓝 0))
    (B : ℝ → ℝ)
    (hbound : ∀ t > 0, ∀ n > 0, d n ≤ 4 * t + B t * ξ n) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε / 8
  have ht : 0 < t := by positivity
  have hlim : Tendsto (fun n => B t * ξ n) atTop (𝓝 0) := by simpa using hξ.const_mul (B t)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (Metric.tendsto_nhds.mp hlim) (ε / 2) (by positivity)] with n hn h
  have hle : B t * ξ n < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using h)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd n)]
  have h' := hbound t ht n hn
  dsimp [t] at h'
  linarith

private theorem norm_sub_real_part (z : ℂ) : ‖z - (z.re : ℂ)‖ = |z.im| := by
  have heq : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The full original SP-13 target over all complex matrix sequences
and all compactly supported continuous complex test functions. -/
theorem target : Target := by
  intro H E f _ hf Hdist hE F hF hS
  have hH (n : ℕ) : (H n).IsHermitian := by
    ext i j
    exact (hf n i j).symm
  choose U hU using (fun n => exists_unitary_schur_form (H n + E n))
  let T (n : ℕ) := (U n : Matrix (Fin n) (Fin n) ℂ)ᴴ * (H n + E n) *
    (U n : Matrix (Fin n) (Fin n) ℂ)
  have htri (n : ℕ) : (T n).IsUpperTriangular := by
    simpa only [T, Matrix.star_eq_conjTranspose] using hU n
  let z (n : ℕ) (i : Fin n) := T n i i
  let x (n : ℕ) (i : Fin n) : ℂ := ((T n i i).re : ℂ)
  obtain ⟨M, hM, hclip⟩ := exists_clip_preserving_test hS
  let a (n : ℕ) (i : Fin n) : ℂ :=
    (clip M (orderedSpectrum (isHermitian_realDiagonal (T n)) i) : ℂ)
  let b (n : ℕ) (i : Fin n) : ℂ :=
    (clip M (orderedSpectrum (isHermitian_unitary_conj (U n) (hH n)) i) : ℂ)
  have hquant t (ht : 0 < t) (n : ℕ) :=
    clipped_schur_spectra_bound (U n) (H n) (E n) (hH n) rfl (htri n) ht hM
  have himag : Tendsto (fun n => meanDistance (z n) (x n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => meanDistance_nonneg (z n) (x n))) _ hE
    apply Eventually.of_forall
    intro n
    unfold meanDistance
    simp only [z, x, norm_sub_real_part]
    exact div_le_div_of_nonneg_right (hquant 1 zero_lt_one n).2 (by positivity)
  have hreal : Tendsto (fun n => meanDistance (a n) (b n)) atTop (𝓝 0) := by
    refine tendsto_meanDistance_of_product_bound _ _ (fun n => meanDistance_nonneg (a n) (b n)) hE
      (fun t => 4 * M * ((1 + 2 / Real.log 2) * t⁻¹)) ?_
    intro t ht n hn
    have hB := (hquant t ht n).1
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [meanDistance, a, b, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ((n : ℝ) * (4 * t) +
          4 * M * ((1 + 2 / Real.log 2) * t⁻¹ * NuclearNorm (E n))) / (n : ℝ) :=
        div_le_div_of_nonneg_right hB hn'.le
      _ = _ := by field_simp
  have hza (n : ℕ) : Empirical (H n + E n) F = testAverage F (z n) := by
    rw [Empirical, roots_eq_schur_diagonal (H n + E n) (U n) (hU n), Multiset.map_map]
    rfl
  have hxa (n : ℕ) : testAverage F (x n) = testAverage F (a n) := by
    simp only [testAverage, x, a, hclip, sum_realDiagonal_orderedSpectrum]
  have hbh (n : ℕ) : testAverage F (b n) = Empirical (H n) F := by
    simp only [testAverage, b, hclip, sum_orderedSpectrum_eq_roots, charpoly_unitary_conj, Empirical]
  have hI := tendsto_testAverage_sub_of_meanDistance hF hS z x himag
  have hR := tendsto_testAverage_sub_of_meanDistance hF hS a b hreal
  have hdif : Tendsto (fun n => Empirical (H n + E n) F - Empirical (H n) F) atTop (𝓝 0) := by
    have hs := hI.add hR
    simp only [zero_add] at hs
    convert hs using 1
    ext n
    rw [hza, ← hbh, ← hxa]
    ring
  simpa only [zero_add, sub_add_cancel] using hdif.add (Hdist F hF hS)

#assert_trust kernel target
#print axioms target

end NLA.Proofs.SP13

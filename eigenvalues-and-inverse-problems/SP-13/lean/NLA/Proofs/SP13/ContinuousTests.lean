import NLA.Proofs.SP13.Quantiles
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Passage from mean spectral distances to continuous compactly supported tests. -/

open Filter
open scoped BigOperators Topology

namespace NLA.Proofs.SP13

/-- Normalized finite test sum, using the same convention as the frozen target. -/
noncomputable def testAverage {n : ℕ} (F : ℂ → ℂ) (a : Fin n → ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ i, F (a i)

/-- Mean distance of paired finite lists. -/
noncomputable def meanDistance {n : ℕ} (a b : Fin n → ℂ) : ℝ :=
  (∑ i, ‖a i - b i‖) / (n : ℝ)

theorem meanDistance_nonneg {n : ℕ} (a b : Fin n → ℂ) : 0 ≤ meanDistance a b := by
  unfold meanDistance
  positivity

/-- A continuous compactly supported test on the complex plane has the same
values on the real line after clipping outside a sufficiently large interval. -/
theorem exists_clip_preserving_test {F : ℂ → ℂ} (hS : HasCompactSupport F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, F (clip M x : ℂ) = F (x : ℂ) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hS.isBounded
  let M := max R 0 + 1
  have hM : 0 ≤ M := by
    dsimp [M]
    linarith [le_max_right R 0]
  have hRM : R < M := by
    dsimp [M]
    linarith [le_max_left R 0]
  have hvanish (y : ℝ) (hy : M ≤ |y|) : F (y : ℂ) = 0 := by
    by_contra hyn
    have hmem := hR (subset_closure (show (y : ℂ) ∈ Function.support F from hyn))
    have hnorm : |y| ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hmem
    linarith
  refine ⟨M, hM, fun x => ?_⟩
  by_cases h₁ : x < -M
  · have hclip : clip M x = -M := by
      simp [clip, show x ≤ M by linarith, h₁.le]
    rw [hclip, hvanish _ (by rw [abs_neg, abs_of_nonneg hM]),
      hvanish _ (by rw [abs_of_nonpos (by linarith : x ≤ 0)]; linarith)]
  by_cases h₂ : M < x
  · have hclip : clip M x = M := by
      simp [clip, h₂.le, show -M ≤ M by linarith]
    rw [hclip, hvanish _ (by rw [abs_of_nonneg hM]),
      hvanish _ (by rw [abs_of_nonneg (by linarith : 0 ≤ x)]; linarith)]
  · rw [clip_eq_self (not_lt.mp h₁) (not_lt.mp h₂)]

private theorem exists_test_difference_bound {F : ℂ → ℂ}
    (hF : Continuous F) (hS : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℂ, ‖F x - F y‖ ≤ ε + C * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := hF.bounded_above_of_compact_support hS
  have hK₀ : 0 ≤ K := (norm_nonneg (F 0)).trans (hK 0)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp (hS.uniformContinuous_of_continuous hF) ε hε
  refine ⟨2 * K / δ, by positivity, fun x y => ?_⟩
  by_cases h : ‖x - y‖ < δ
  · have hxy : dist x y < δ := by simpa only [dist_eq_norm] using h
    have h' : ‖F x - F y‖ < ε := by simpa only [dist_eq_norm] using hmod hxy
    have hp : 0 ≤ (2 * K / δ) * ‖x - y‖ := by positivity
    linarith
  · have hn : ‖F x - F y‖ ≤ 2 * K := by
      exact (norm_sub_le _ _).trans (by linarith [hK x, hK y])
    have hm := mul_le_mul_of_nonneg_left (not_lt.mp h) (show 0 ≤ 2 * K / δ by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at hm
    linarith

private theorem norm_testAverage_sub_le {n : ℕ} {F : ℂ → ℂ} {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : ∀ x y : ℂ, ‖F x - F y‖ ≤ ε + C * ‖x - y‖)
    (a b : Fin n → ℂ) :
    ‖testAverage F a - testAverage F b‖ ≤ ε + C * meanDistance a b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [testAverage, meanDistance] using hε
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [testAverage, testAverage, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one]
  have hnabs : ‖(n : ℂ)‖ = (n : ℝ) := by simp
  rw [hnabs]
  have hsum :
      ‖∑ i, (F (a i) - F (b i))‖ ≤ ∑ i, (ε + C * ‖a i - b i‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hC (a i) (b i)))
  calc
    _ ≤ (1 / (n : ℝ)) * ∑ i, (ε + C * ‖a i - b i‖) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, meanDistance]
      field_simp

/-- Mean distance going to zero suffices for convergence of the difference
of the two tested empirical sums. -/
theorem tendsto_testAverage_sub_of_meanDistance {F : ℂ → ℂ}
    (hF : Continuous F) (hS : HasCompactSupport F)
    (a b : (n : ℕ) → Fin n → ℂ)
    (h : Tendsto (fun n => meanDistance (a n) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => testAverage F (a n) - testAverage F (b n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, _, hC⟩ := exists_test_difference_bound hF hS (by linarith : 0 < ε / 2)
  have hc : Tendsto (fun n => C * meanDistance (a n) (b n)) atTop (𝓝 0) := by
    simpa using h.const_mul C
  filter_upwards [(Metric.tendsto_nhds.mp hc) (ε / 2) (by linarith)] with n hn
  have hn' : C * meanDistance (a n) (b n) < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hn)
  rw [dist_zero_right]
  exact (norm_testAverage_sub_le (by linarith) hC _ _).trans_lt (by linarith)

#print axioms tendsto_testAverage_sub_of_meanDistance

end NLA.Proofs.SP13

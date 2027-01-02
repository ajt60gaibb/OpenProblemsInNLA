import NLA.TR21.Expectation
import NLA.TR21.Reduction
import NLA.TR21.Variance

/-! The full TR-21 comparison, assembled from the bounded proof and the
reduction for arbitrary integrable centered entry laws. -/

open Finset MeasureTheory

namespace NLA.Statements.TR21

theorem boundedSymmetricComparison : BoundedSymmetricComparison := by
  intro r hr
  refine ⟨expectationConstant r, expectationConstant_pos r, ?_⟩
  intro n hn μ hprob hsym b hb hbdd
  have hr0 : 0 < r := by omega
  have hn0 (j : Fin r) : 0 < n j := (by norm_num : 0 < 2).trans_le (hn j)
  let N := (univ : Finset (Fin r)).sup n
  let F := FiberScale r n μ
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup univ ⟨⟨0, hr0⟩, mem_univ _⟩ n
  have hR : Real.sqrt ((N : ℝ) * ∫ z, z ^ 2 ∂μ) ≤ F + b := by
    change N = n j at hj
    rw [hj]
    exact (sqrt_varianceScale_le_fiberScale hn0 hb hbdd j).trans
      (add_le_add_left (integral_fiberMaximum_le_fiberScale μ j) b)
  refine (bounded_expectedInjectiveNorm_le hsym hb hbdd hr0 hn).trans ?_
  apply mul_le_mul_of_nonneg_left _ (expectationConstant_pos r).le
  change b + Real.sqrt ((N : ℝ) * ∫ z, z ^ 2 ∂μ) + (r : ℝ) * F ≤
    2 * b + ((r : ℝ) + 1) * F
  linarith

end NLA.Statements.TR21

import AC04Target

namespace AlgebraicComplexity.Examples

open Tensor Filter
open scoped Topology

theorem canonicalSmallCW_limit_gt_three :
    ∃ r : ℝ, 3 < r ∧
      Tendsto (Growth.nthRootSeq fun n ↦ (rankPowerSequence (canonicalSmallCW ℂ) n : ℝ))
        atTop (𝓝 r) := by
  sorry

theorem canonicalSmallCW_no_limit_three :
    ¬ Tendsto (Growth.nthRootSeq fun n ↦ (rankPowerSequence (canonicalSmallCW ℂ) n : ℝ))
      atTop (𝓝 3) := by
  sorry

end AlgebraicComplexity.Examples

import NLA.TR23.RankLimit
import NLA.TR23.AlgebraicCover

namespace NLA.TR23

noncomputable section

/-- The explicit separating witness has the two published coordinate terms. -/
theorem yWitness_hasRankLE : HasRankLE yWitness 2 := by
  let δ₃ (j : Fin 2) (i : Fin 3) : ℂ := if i = j.castLE (by decide) then 1 else 0
  let δ₂ (j i : Fin 2) : ℂ := if i = j then 1 else 0
  refine ⟨δ₃, δ₃, δ₃, δ₂, ?_⟩
  rintro ⟨a, b, c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [yWitness, intoWitness, _root_.TR23.Geometry.y,
      _root_.TR23.Geometry.coordinateTerm, _root_.TR23.Geometry.encode,
      δ₃, δ₂, Fin.sum_univ_two, Fin.ext_iff, finProdFinEquiv]

theorem two_le_cutoff : (2 : ℝ) ≤ cutoff := by
  unfold cutoff
  calc
    (2 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ (62 : ℝ) ^ (1 / 3 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      norm_num [Real.rpow_natCast]

theorem yWitness_mem_sublevel : yWitness ∈ sublevel cutoff :=
  mem_sublevel_of_rank_le yWitness_hasRankLE two_le_cutoff

end

end NLA.TR23

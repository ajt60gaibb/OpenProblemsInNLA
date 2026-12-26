import NLA.TR23.Assemble
import NLA.TR23.C18Asymptotic
import NLA.TR23.PowerMinor
import NLA.TR23.SourceBound

namespace NLA.TR23

/-- The exact complex four-mode sublevel at the original cutoff is reducible. -/
theorem counterexample : Target := by
  have hx : xWitness ∈ sublevel cutoff := by
    apply xWitness_of_exchange_growth
    · intro N
      rw [exchangeTarget_decomposition]
      exact exchange_target_rank_bound N
    · intro N₀
      obtain ⟨t, ht, q, hq, f, g, j, hmatch⟩ := C18.coordinate_subrank_growth N₀
      exact ⟨t, ht, q, hq, f, g, j, auxiliary_matching_cast f g j hmatch⟩
  exact ⟨fun T N _ ↦ tensorRank_isLeast (power T N), rootSequence_tendsto,
    closed_cover_from_witnesses sublevel_minorVanishing hx yWitness_mem_sublevel⟩

end NLA.TR23

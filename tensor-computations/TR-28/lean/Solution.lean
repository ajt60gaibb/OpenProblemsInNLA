import NLA.TR28.FiniteLower
import NLA.TR28.HashLimit
import NLA.TR28.TwoMode

namespace NLA.TR28

/-- The complete entropy law for Dicke tensors with arbitrary complex restrictions. -/
theorem target : Target := by
  intro n hn d hd
  have hk : 2 ≤ modeCount d := hn.trans (modeCount_ge_alphabet hd)
  refine ⟨fun N _ => subrank_isGreatest d hk N, tendsto_of_lowerRates d hn hd ?_⟩
  by_cases hk3 : 3 ≤ modeCount d
  · obtain ⟨P, hP⟩ := exists_finite_hash_certificate hk3 hd
    exact lowerRates_of_hash_certificate d hk3 (collisionBeta d)
      (collisionBeta_nonneg hk3 hd) (collisionBeta_mul hk3)
      (possibleCollisionSpans d).card P hP
  · exact twoMode_lowerRates hn hd (by omega)

end NLA.TR28

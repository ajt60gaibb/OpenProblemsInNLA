import NLA.TR29.Upper
import NLA.TR29.Lower

namespace NLA.TR29

/-- The exact fixed-block rank of every original product of W tensors. -/
theorem target : Target := by
  intro k hk d hd
  have hk' : 0 < k := by omega
  have hd' : ∀ i, 2 ≤ d i := fun i => by have := hd i; omega
  exact ⟨rank_upper hk' d hd', fun _ h => rank_lower_exact hk' hd' h⟩

#print axioms target

end NLA.TR29

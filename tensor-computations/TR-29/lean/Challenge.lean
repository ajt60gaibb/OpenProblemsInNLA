import NLA.TR29.Moments

namespace NLA.TR29

theorem upper_checkpoint {k : ℕ} (hk : 0 < k) (d : Fin k → ℕ)
    (hd : ∀ i, 2 ≤ d i) : HasDecomposition d (termCount d) := by
  sorry

theorem affine_checkpoint {k r : ℕ} {d : Fin k → ℕ}
    (h : HasDecomposition d r) : HasAffineMoments d r := by
  sorry

theorem lower_checkpoint {k r : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    (h : HasDecomposition d r) : 2 ^ k ≤ r := by
  sorry

end NLA.TR29

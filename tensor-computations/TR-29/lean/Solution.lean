import NLA.TR29.Upper
import NLA.TR29.BilinearGram

namespace NLA.TR29

theorem upper_checkpoint {k : ℕ} (hk : 0 < k) (d : Fin k → ℕ)
    (hd : ∀ i, 2 ≤ d i) : HasDecomposition d (termCount d) :=
  rank_upper hk d hd

theorem affine_checkpoint {k r : ℕ} {d : Fin k → ℕ}
    (h : HasDecomposition d r) : HasAffineMoments d r :=
  h.toAffineMoments

theorem lower_checkpoint {k r : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    (h : HasDecomposition d r) : 2 ^ k ≤ r :=
  rank_lower_basic hd h

#print axioms upper_checkpoint
#print axioms affine_checkpoint
#print axioms lower_checkpoint

end NLA.TR29

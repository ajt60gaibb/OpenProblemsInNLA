import NLA.AC12.FastPacked

set_option autoImplicit false

namespace NLA.AC12

/-- Ignore coordinates that cannot be supplied by the available common columns. -/
def supportedValue (r m : ℕ) (read : ℕ → ℤ) (mask : ℕ) : ℤ :=
  if r - mask.bitIndices.length ≤ m then read mask else 0

theorem permuteMask_lt {r mask : ℕ} (h : mask < 2 ^ r) (π : Equiv.Perm (Fin r)) :
    permuteMask π mask < 2 ^ r := by
  rw [permuteMask_eq_subsetMask_map h]
  exact subsetMask_lt _

theorem permuteMask_bitIndices_length {r mask : ℕ} (h : mask < 2 ^ r)
    (π : Equiv.Perm (Fin r)) : (permuteMask π mask).bitIndices.length = mask.bitIndices.length := by
  rw [← card_maskSubset (permuteMask_lt h π), ← card_maskSubset h]
  rw [permuteMask_eq_subsetMask_map h, maskSubset_subsetMask, Finset.card_map]

/-- A checked permutation needs comparisons only at feasible coordinates. -/
def agreesOnSupport {r : ℕ} (m : ℕ) (q stored : ℕ → ℤ) (π : Equiv.Perm (Fin r)) : Bool :=
  ((List.range (2 ^ r)).filter fun mask => decide (r - mask.bitIndices.length ≤ m)).all
    (fun mask => q mask == stored (permuteMask π mask))

theorem agreesOnSupport_sound {r m : ℕ} (q stored : ℕ → ℤ) (π : Equiv.Perm (Fin r))
    (hzero : ∀ mask < 2 ^ r, m < r - mask.bitIndices.length → q mask = 0)
    (hcheck : agreesOnSupport m q stored π = true) :
    readDense q = relabelProfile (readDense (supportedValue r m stored)) π := by
  apply readDense_eq_relabel_of_agrees
  apply List.all_eq_true.mpr
  intro mask hmask
  have bound := List.mem_range.mp hmask
  have same := permuteMask_bitIndices_length bound π
  rw [supportedValue, same]
  by_cases valid : r - mask.bitIndices.length ≤ m
  · have member : mask ∈ (List.range (2 ^ r)).filter
          (fun mask => decide (r - mask.bitIndices.length ≤ m)) := by
      exact List.mem_filter.mpr ⟨hmask, decide_eq_true valid⟩
    simpa only [if_pos valid] using List.all_eq_true.mp hcheck mask member
  · simp [valid, hzero mask bound (Nat.lt_of_not_ge valid)]

theorem sparseDenseUpdate_sound (r m row : ℕ) (q stored : ℕ → ℤ)
    (π : Equiv.Perm (Fin (r + 1)))
    (hcheck : agreesOnSupport m (denseUpdate r m q row) stored π = true) :
    appendProfile m (readDense q) (rowSigns r row) =
      relabelProfile (readDense (supportedValue (r + 1) m stored)) π := by
  rw [← readDense_denseUpdate]
  apply agreesOnSupport_sound _ _ _ _ hcheck
  intro mask _ invalid
  simp [denseUpdate, Nat.not_le_of_gt invalid]

#assert_trust kernel sparseDenseUpdate_sound
#print axioms sparseDenseUpdate_sound

end NLA.AC12

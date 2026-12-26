import NLA.AC12.ReplayMasks

open Finset

set_option autoImplicit false

namespace NLA.AC12

def signAt (row i : ℕ) : ℤ := if row.testBit i then -1 else 1

def rowSigns (r row : ℕ) (i : Option (Fin r)) : ℤ :=
  signAt row (finSuccEquivLast.symm i).val

theorem rowSigns_allowed (r row : ℕ) (j : Option (Fin r)) :
    rowSigns r row j = -1 ∨ rowSigns r row j = 1 := by
  unfold rowSigns signAt
  split <;> simp

theorem exists_rowSigns {r : ℕ} (signs : Option (Fin r) → ℤ)
    (allowed : ∀ j, signs j = -1 ∨ signs j = 1) :
    ∃ row < 2 ^ (r + 1), rowSigns r row = signs := by
  let negatives := (univ : Finset (Fin (r + 1))).filter fun j => signs (finSuccEquivLast j) = -1
  refine ⟨subsetMask negatives, subsetMask_lt _, ?_⟩
  funext j
  have bit : (subsetMask negatives).testBit (finSuccEquivLast.symm j).val ↔ signs j = -1 := by
    rw [← mem_maskSubset, maskSubset_subsetMask]
    simp [negatives]
  rcases allowed j with h | h
  · simp [rowSigns, signAt, bit.mpr h, h]
  · have clear : (subsetMask negatives).testBit (finSuccEquivLast.symm j).val = false :=
      Bool.eq_false_iff.mpr (fun set => by simpa [h] using bit.mp set)
    simp [rowSigns, signAt, clear, h]

def readDense {r : ℕ} (q : ℕ → ℤ) (s : Finset (Fin r)) : ℤ := q (subsetMask s)

/-- Each output coordinate uses only its selected old bits and the new sign. -/
def denseUpdate (r m : ℕ) (q : ℕ → ℤ) (row mask : ℕ) : ℤ :=
  let missing := r + 1 - mask.bitIndices.length
  let old := mask % 2 ^ r
  if missing ≤ m then
    ((missing : ℤ) + (if mask.testBit r then signAt row r else 0)) * q old +
      (old.bitIndices.map fun i => signAt row i * q (old ^^^ 2 ^ i)).sum
  else 0

theorem denseUpdate_eq_appendProfile {r m row mask : ℕ} (q : ℕ → ℤ) (small : mask < 2 ^ (r + 1)) :
    denseUpdate r m q row mask =
      appendProfile m (readDense q) (rowSigns r row) (maskSubset (r + 1) mask) := by
  let old := mask % 2 ^ r
  have oldSmall : old < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have cardBound : (maskSubset (r + 1) mask).card ≤ r + 1 := by
    simpa only [Fintype.card_fin] using (card_le_univ (s := maskSubset (r + 1) mask))
  have lengthBound : mask.bitIndices.length ≤ r + 1 := (card_maskSubset small) ▸ cardBound
  have removed (i : Fin r) (member : i ∈ maskSubset r old) :
      subsetMask ((maskSubset r old).erase i) = old ^^^ 2 ^ i.val := by
    have active := (mem_maskSubset i).mp member
    have eq := maskSubset_xor_delete i active
    have smallXor : old ^^^ 2 ^ i.val < 2 ^ r :=
      Nat.xor_lt_two_pow oldSmall (Nat.pow_lt_pow_right (by decide) i.isLt)
    rw [← eq, subsetMask_maskSubset smallXor]
  have signOld (i : Fin r) : rowSigns r row (some i) = signAt row i.val := by
    rw [rowSigns, finSuccEquivLast_symm_some]
    rfl
  have signNew : rowSigns r row none = signAt row r := by
    rw [rowSigns, finSuccEquivLast_symm_none]
    rfl
  have sumEq : (∑ j ∈ maskSubset r old,
      rowSigns r row (some j) * readDense q ((maskSubset r old).erase j)) =
      (old.bitIndices.map fun i => signAt row i * q (old ^^^ 2 ^ i)).sum := by
    rw [← sum_maskSubset oldSmall]
    apply sum_congr rfl
    intro i hi
    rw [signOld, readDense, removed i hi]
  unfold appendProfile updateProfile denseUpdate
  rw [card_map, card_maskSubset small, oldActive_maskSubset, signNew]
  simp only [lengthBound, true_and, last_mem_maskSubset]
  change _ = if r + 1 - mask.bitIndices.length ≤ m then _ else _
  rw [show readDense q (maskSubset r old) = q old by simp [readDense, oldSmall], sumEq]

/-- Integer pruning as a sum over machine order masks. -/
def densePruningBound (r p : ℕ) (q : ℕ → ℤ) : ℤ :=
  (p.factorial : ℤ) * ((List.range (2 ^ r)).map fun mask =>
    (p.choose (r - mask.bitIndices.length) : ℤ) * |q mask|).sum

theorem densePruningBound_eq_pruningBound (r p : ℕ) (q : ℕ → ℤ) :
    densePruningBound r p q = pruningBound p (fun s : Finset (Fin r) => readDense q s) := by
  unfold densePruningBound pruningBound
  congr 1
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (subsetMaskEquiv r).symm
  intro mask
  change ((p.choose (r - mask.val.bitIndices.length) : ℕ) : ℤ) * |q mask.val| =
    (p.choose (r - (maskSubset r mask.val).card) : ℤ) * |readDense q (maskSubset r mask.val)|
  rw [card_maskSubset mask.isLt, readDense, subsetMask_maskSubset mask.isLt]

theorem readDense_denseUpdate (r m row : ℕ) (q : ℕ → ℤ) :
    (fun s : Finset (Fin (r + 1)) => readDense (denseUpdate r m q row) s) =
      appendProfile m (readDense q) (rowSigns r row) := by
  funext s
  rw [readDense, denseUpdate_eq_appendProfile q (subsetMask_lt s), maskSubset_subsetMask]

#assert_trust kernel exists_rowSigns
#assert_trust kernel denseUpdate_eq_appendProfile
#assert_trust kernel densePruningBound_eq_pruningBound

end NLA.AC12

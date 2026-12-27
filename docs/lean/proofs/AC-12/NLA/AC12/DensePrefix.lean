import NLA.AC12.DenseReplay
import NLA.AC12.ReplayAffine

open Finset

set_option autoImplicit false

namespace NLA.AC12

/-- The coefficient at a selected bit of the new row. The last bit
keeps the old mask and an old bit deletes its column. -/
def denseAffineCoefficient (r : ℕ) (q : ℕ → ℤ) (mask i : ℕ) : ℤ :=
  let old := mask % 2 ^ r
  if i = r then q old else q (old ^^^ 2 ^ i)

/-- A bit of `fixed` marks a sign already set, with its value stored in `row`. -/
def densePartialCoordinate (r m : ℕ) (q : ℕ → ℤ) (fixed row mask : ℕ) : ℤ :=
  let missing := r + 1 - mask.bitIndices.length
  if missing ≤ m then
    let coefficient := denseAffineCoefficient r q mask
    |(missing : ℤ) * q (mask % 2 ^ r) + (mask.bitIndices.map fun i =>
      if fixed.testBit i then coefficient i * signAt row i else 0).sum| +
      (mask.bitIndices.map fun i => if fixed.testBit i then 0 else |coefficient i|).sum
  else 0

/-- Integer upper bound for all completions of the signs indicated by `fixed`. -/
def densePartialBound (r m : ℕ) (q : ℕ → ℤ) (fixed row : ℕ) : ℤ :=
  (m.factorial : ℤ) * ((List.range (2 ^ (r + 1))).map fun mask =>
    (m.choose (r + 1 - mask.bitIndices.length) : ℤ) *
      densePartialCoordinate r m q fixed row mask).sum

/-- The undecided signs, in the mathematical row indexing. -/
def remainingSigns (r fixed : ℕ) : Finset (Option (Fin r)) :=
  univ.filter fun j => !(fixed.testBit (finSuccEquivLast.symm j).val)

private theorem sum_denseAffineCoefficient {r m mask : ℕ} (q : ℕ → ℤ)
    (small : mask < 2 ^ (r + 1)) (feasible : r + 1 - mask.bitIndices.length ≤ m)
    (f : ℕ → ℤ → ℤ) (zero : ∀ i, f i 0 = 0) :
    (∑ j : Option (Fin r), f (finSuccEquivLast.symm j).val
      (updateCoefficient m r (readDense q)
        ((maskSubset (r + 1) mask).map finSuccEquivLast.toEmbedding) j)) =
      (mask.bitIndices.map fun i => f i (denseAffineCoefficient r q mask i)).sum := by
  let s := maskSubset (r + 1) mask
  let S := s.map finSuccEquivLast.toEmbedding
  let old := mask % 2 ^ r
  have oldSmall : old < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have cardBound : s.card ≤ r + 1 := by simpa only [Fintype.card_fin] using card_le_univ (s := s)
  have size : S.card = mask.bitIndices.length := by simp [S, s, card_maskSubset small]
  have ok : S.card ≤ r + 1 ∧ r + 1 - S.card ≤ m :=
    ⟨by simpa [S] using cardBound, by simpa only [size] using feasible⟩
  have coeff (i : Fin (r + 1)) (inS : i ∈ s) :
      updateCoefficient m r (readDense q) S (finSuccEquivLast i) =
        denseAffineCoefficient r q mask i.val := by
    have mem : finSuccEquivLast i ∈ S := mem_map_equiv.mpr (by simpa using inS)
    rw [updateCoefficient.eq_def, if_pos ⟨ok, mem⟩]
    have act : oldActive S = maskSubset r old := oldActive_maskSubset r mask
    induction i using Fin.lastCases with
    | last =>
      rw [finSuccEquivLast_last, act, readDense, subsetMask_maskSubset oldSmall]
      simp [denseAffineCoefficient, old]
    | cast i =>
      have hmem : i ∈ maskSubset r old := by
        rw [← act, mem_oldActive, ← finSuccEquivLast_castSucc]
        exact mem
      have active : old.testBit i.val := (mem_maskSubset _).mp hmem
      have hxor : old ^^^ 2 ^ i.val < 2 ^ r :=
        Nat.xor_lt_two_pow oldSmall (Nat.pow_lt_pow_right (by decide) i.isLt)
      rw [finSuccEquivLast_castSucc, act]
      change q (subsetMask ((maskSubset r old).erase i)) = _
      rw [← maskSubset_xor_delete i active, subsetMask_maskSubset hxor]
      simp [denseAffineCoefficient, old, i.isLt.ne]
  have unused (i : Fin (r + 1)) (notin : i ∉ s) :
      updateCoefficient m r (readDense q) S (finSuccEquivLast i) = 0 := by
    have hm : finSuccEquivLast i ∉ S := by simpa [S] using notin
    simp [updateCoefficient, hm]
  change (∑ j, f (finSuccEquivLast.symm j).val
      (updateCoefficient m r (readDense q) S j)) = _
  rw [← finSuccEquivLast.sum_comp (fun j => f (finSuccEquivLast.symm j).val
    (updateCoefficient m r (readDense q) S j))]
  simp only [Equiv.symm_apply_apply]
  rw [← sum_subset (subset_univ s) (fun i _ hi => by rw [unused i hi, zero])]
  rw [← sum_maskSubset small]
  apply sum_congr rfl
  intro i hi
  rw [coeff i hi]

private theorem densePartialCoordinate_eq {r m mask : ℕ} (q : ℕ → ℤ) (fixed row : ℕ)
    (small : mask < 2 ^ (r + 1)) :
    let S := (maskSubset (r + 1) mask).map finSuccEquivLast.toEmbedding
    densePartialCoordinate r m q fixed row mask =
      |updateConstant m r (readDense q) S + ∑ j ∈ univ \ remainingSigns r fixed,
        updateCoefficient m r (readDense q) S j * rowSigns r row j| +
      ∑ j ∈ remainingSigns r fixed, |updateCoefficient m r (readDense q) S j| := by
  let S := (maskSubset (r + 1) mask).map finSuccEquivLast.toEmbedding
  let C := fun j => updateCoefficient m r (readDense q) S j
  let old := mask % 2 ^ r
  have oldSmall : old < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have size : S.card = mask.bitIndices.length := by simp [S, card_maskSubset small]
  have cardBound : S.card ≤ r + 1 := by
    rw [show S.card = (maskSubset (r + 1) mask).card by simp [S]]
    simpa only [Fintype.card_fin] using card_le_univ (s := maskSubset (r + 1) mask)
  change densePartialCoordinate r m q fixed row mask =
    |updateConstant m r (readDense q) S + ∑ j ∈ univ \ remainingSigns r fixed,
        C j * rowSigns r row j| + ∑ j ∈ remainingSigns r fixed, |C j|
  by_cases h : r + 1 - mask.bitIndices.length ≤ m
  · have ok : S.card ≤ r + 1 ∧ r + 1 - S.card ≤ m :=
      ⟨cardBound, by rw [size]; exact h⟩
    have base : updateConstant m r (readDense q) S = (r + 1 - mask.bitIndices.length : ℕ) * q old := by
      rw [updateConstant, if_pos ok, size]
      change _ * readDense q (oldActive
        ((maskSubset (r + 1) mask).map finSuccEquivLast.toEmbedding)) = _
      rw [oldActive_maskSubset, readDense, subsetMask_maskSubset oldSmall]
    have knownSet : univ \ remainingSigns r fixed =
        univ.filter (fun j : Option (Fin r) => fixed.testBit (finSuccEquivLast.symm j).val) := by
      ext j
      simp [remainingSigns]
    have hknown : (∑ j ∈ univ \ remainingSigns r fixed, C j * rowSigns r row j) =
        (mask.bitIndices.map fun i => if fixed.testBit i then
          denseAffineCoefficient r q mask i * signAt row i else 0).sum := by
      rw [knownSet, sum_filter]
      exact sum_denseAffineCoefficient q small h (fun i c =>
        if fixed.testBit i then c * signAt row i else 0) (by intro i; simp)
    have hunknown : (∑ j ∈ remainingSigns r fixed, |C j|) =
        (mask.bitIndices.map fun i => if fixed.testBit i then 0
          else |denseAffineCoefficient r q mask i|).sum := by
      unfold remainingSigns
      rw [sum_filter]
      calc
        _ = ∑ j : Option (Fin r), (if fixed.testBit (finSuccEquivLast.symm j).val
          then 0 else |C j|) := by
          apply sum_congr rfl
          intro j _
          cases fixed.testBit (finSuccEquivLast.symm j).val <;> simp
        _ = _ := sum_denseAffineCoefficient q small h
          (fun i c => if fixed.testBit i then 0 else |c|) (by intro i; simp)
    rw [densePartialCoordinate, if_pos h, base, hknown, hunknown]
  · have notok : ¬ (S.card ≤ r + 1 ∧ r + 1 - S.card ≤ m) :=
      fun ok => h (size ▸ ok.2)
    simp only [densePartialCoordinate, h, if_false, updateConstant, notok, C, updateCoefficient,
      false_and, zero_mul, sum_const_zero, add_zero, abs_zero]

/-- The bitmask computation is exactly the upper bound in
`pruningBound_le_partialSigns`, with no unverified coordinates. -/
theorem densePartialBound_eq (r m : ℕ) (q : ℕ → ℤ) (fixed row : ℕ) :
    densePartialBound r m q fixed row = (m.factorial : ℤ) *
      ∑ s : Finset (Fin (r + 1)), (m.choose (r + 1 - s.card) : ℤ) *
        (|updateConstant m r (readDense q) (s.map finSuccEquivLast.toEmbedding) +
          ∑ j ∈ univ \ remainingSigns r fixed,
            updateCoefficient m r (readDense q) (s.map finSuccEquivLast.toEmbedding) j *
              rowSigns r row j| +
          ∑ j ∈ remainingSigns r fixed,
            |updateCoefficient m r (readDense q) (s.map finSuccEquivLast.toEmbedding) j|) := by
  unfold densePartialBound
  congr 1
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (subsetMaskEquiv (r + 1)).symm
  intro mask
  have hcard := card_maskSubset mask.isLt
  have hcoord := densePartialCoordinate_eq (m := m) q fixed row mask.isLt
  rw [show (subsetMaskEquiv (r + 1)).symm mask = maskSubset (r + 1) mask.val from rfl,
    hcard, hcoord]

/-- Agreement on fixed bits suffices to bound the appended profile for an
arbitrary completion. -/
theorem pruningBound_le_densePartialBound (r m : ℕ) (q : ℕ → ℤ) (fixed row completed : ℕ)
    (agree : row &&& fixed = completed &&& fixed) :
    pruningBound m (appendProfile m (readDense q) (rowSigns r completed)) ≤
      densePartialBound r m q fixed row := by
  have bounded (j : Option (Fin r)) (_ : j ∈ remainingSigns r fixed) : |rowSigns r completed j| ≤ 1 := by
    rcases rowSigns_allowed r completed j with h | h <;> simp [h]
  have bound := pruningBound_le_partialSigns m (readDense q) (rowSigns r completed)
    (remainingSigns r fixed) bounded
  have sameSign (j : Option (Fin r)) (hj : j ∈ univ \ remainingSigns r fixed) :
      rowSigns r completed j = rowSigns r row j := by
    have set : fixed.testBit (finSuccEquivLast.symm j).val := by simpa [remainingSigns] using hj
    have h := congrArg (fun n : ℕ => n.testBit (finSuccEquivLast.symm j).val) agree
    simp only [Nat.testBit_and, show fixed.testBit (finSuccEquivLast.symm j).val = true from set,
      Bool.and_true] at h
    simp only [rowSigns, signAt, h]
  apply bound.trans_eq
  rw [densePartialBound_eq]
  congr 1
  apply sum_congr rfl
  intro s _
  congr 3
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [sameSign j hj]

/-- A kernel-executable certificate that the whole indicated sign subtree can
be pruned at the specified target. -/
def checkPartialBound (r m target : ℕ) (q : ℕ → ℤ) (fixed row : ℕ) : Bool :=
  decide (densePartialBound r m q fixed row < (target : ℤ))

theorem checkPartialBound_sound (r m target : ℕ) (q : ℕ → ℤ) (fixed row completed : ℕ)
    (agree : row &&& fixed = completed &&& fixed)
    (checked : checkPartialBound r m target q fixed row = true) :
    pruningBound m (appendProfile m (readDense q) (rowSigns r completed)) < (target : ℤ) :=
  (pruningBound_le_densePartialBound r m q fixed row completed agree).trans_lt
    (of_decide_eq_true checked)

#assert_trust kernel densePartialBound_eq
#assert_trust kernel checkPartialBound_sound

end NLA.AC12

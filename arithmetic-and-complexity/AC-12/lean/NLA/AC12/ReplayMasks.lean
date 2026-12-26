import NLA.AC12.Coverage
import Mathlib.Combinatorics.Colex

open Finset

set_option autoImplicit false

namespace NLA.AC12

def maskSubset (r mask : ℕ) : Finset (Fin r) :=
  univ.filter fun j => mask.testBit j.val

def subsetMask {r : ℕ} (s : Finset (Fin r)) : ℕ :=
  ∑ j ∈ s, 2 ^ j.val

@[simp] theorem mem_maskSubset {r mask : ℕ} (j : Fin r) :
    j ∈ maskSubset r mask ↔ mask.testBit j.val := by simp [maskSubset]

private theorem bitIndices_subsetMask {r : ℕ} (s : Finset (Fin r)) :
    (subsetMask s).bitIndices.toFinset = s.map Fin.valEmbedding := by
  simpa [subsetMask, sum_map] using toFinset_bitIndices_sum_two_pow (s.map Fin.valEmbedding)

theorem testBit_subsetMask {r : ℕ} (s : Finset (Fin r)) (i : ℕ) :
    (subsetMask s).testBit i ↔ ∃ j ∈ s, (j : ℕ) = i := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, bitIndices_subsetMask, mem_map]
  rfl

@[simp] theorem maskSubset_subsetMask {r : ℕ} (s : Finset (Fin r)) :
    maskSubset r (subsetMask s) = s := by
  ext j
  simp [testBit_subsetMask, Fin.val_inj]

theorem subsetMask_lt {r : ℕ} (s : Finset (Fin r)) : subsetMask s < 2 ^ r := by
  by_contra! large
  obtain ⟨i, hi, active⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow large
  obtain ⟨j, _, equal⟩ := (testBit_subsetMask s i).mp active
  omega

private theorem indices_lt_of_testBit {r mask i : ℕ} (small : mask < 2 ^ r)
    (active : mask.testBit i) : i < r := by
  by_contra! h
  have zero := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) h))
  simp [zero] at active

@[simp] theorem subsetMask_maskSubset {r mask : ℕ} (small : mask < 2 ^ r) :
    subsetMask (maskSubset r mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [testBit_subsetMask]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (mem_maskSubset j).mp hj
  · intro active
    let j : Fin r := ⟨i, indices_lt_of_testBit small active⟩
    exact ⟨j, (mem_maskSubset j).mpr active, rfl⟩

theorem maskSubset_map_val {r mask : ℕ} (small : mask < 2 ^ r) :
    (maskSubset r mask).map Fin.valEmbedding = mask.bitIndices.toFinset := by
  ext i
  rw [mem_map, List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (mem_maskSubset j).mp hj
  · intro active
    let j : Fin r := ⟨i, indices_lt_of_testBit small active⟩
    exact ⟨j, (mem_maskSubset j).mpr active, rfl⟩

theorem card_maskSubset {r mask : ℕ} (small : mask < 2 ^ r) :
    (maskSubset r mask).card = mask.bitIndices.length := by
  rw [← card_map Fin.valEmbedding, maskSubset_map_val small, List.toFinset_card_of_nodup Nat.bitIndices_nodup]

theorem sum_maskSubset {α : Type} [AddCommMonoid α] {r mask : ℕ}
    (small : mask < 2 ^ r) (f : ℕ → α) :
    (∑ j ∈ maskSubset r mask, f j.val) = (mask.bitIndices.map f).sum := by
  calc
    _ = ∑ i ∈ (maskSubset r mask).map Fin.valEmbedding, f i := (sum_map _ _ _).symm
    _ = _ := by rw [maskSubset_map_val small, List.sum_toFinset _ Nat.bitIndices_nodup]

theorem maskSubset_xor_delete {r mask : ℕ} (j : Fin r) (active : mask.testBit j.val) :
    maskSubset r (mask ^^^ 2 ^ j.val) = (maskSubset r mask).erase j := by
  ext i
  rw [mem_maskSubset, mem_erase, mem_maskSubset, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases same : i = j
  · subst i
    simp [active]
  · have distinct : j.val ≠ i.val := fun h => same (Fin.ext h.symm)
    simp [same, distinct]

theorem oldActive_maskSubset (r mask : ℕ) :
    oldActive ((maskSubset (r + 1) mask).map finSuccEquivLast.toEmbedding) =
      maskSubset r (mask % (2 ^ r)) := by
  ext j
  rw [mem_oldActive, mem_map_equiv, finSuccEquivLast_symm_some, mem_maskSubset,
    mem_maskSubset, Nat.testBit_mod_two_pow]
  simp [j.isLt]

theorem last_mem_maskSubset (r mask : ℕ) :
    none ∈ (maskSubset (r + 1) mask).map finSuccEquivLast.toEmbedding ↔ mask.testBit r := by
  rw [mem_map_equiv, finSuccEquivLast_symm_none, mem_maskSubset]
  rfl

/-- Bounded natural masks enumerate each subset exactly once. -/
def subsetMaskEquiv (r : ℕ) : Finset (Fin r) ≃ Fin (2 ^ r) where
  toFun s := ⟨subsetMask s, subsetMask_lt s⟩
  invFun m := maskSubset r m.val
  left_inv := maskSubset_subsetMask
  right_inv m := Fin.ext (subsetMask_maskSubset m.isLt)

end NLA.AC12

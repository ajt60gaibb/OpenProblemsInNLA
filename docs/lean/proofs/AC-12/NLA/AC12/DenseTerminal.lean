import NLA.AC12.DenseCertificate
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace NLA.AC12

def cofactorMagnitude (q : ℕ → ℤ) (j : Fin 11) : ℕ :=
  (readDense q (cofactorMask (terminalColumn.symm j))).natAbs

def cofactorOrder (q : ℕ → ℤ) : List (Fin 11) :=
  (List.finRange 11).insertionSort fun a b => cofactorMagnitude q a ≤ cofactorMagnitude q b

private theorem cofactorOrder_perm (q : ℕ → ℤ) : List.Perm (cofactorOrder q) (List.finRange 11) :=
  List.perm_insertionSort _ _

private theorem cofactorOrder_length (q : ℕ → ℤ) : (cofactorOrder q).length = 11 :=
  (cofactorOrder_perm q).length_eq.trans List.length_finRange

def orderedCofactor (q : ℕ → ℤ) (i : Fin 11) : Fin 11 :=
  (cofactorOrder q).get (Fin.cast (cofactorOrder_length q).symm i)

theorem orderedCofactor_surjective (q : ℕ → ℤ) : Function.Surjective (orderedCofactor q) := by
  intro j
  have hmem : j ∈ cofactorOrder q := (cofactorOrder_perm q).mem_iff.mpr (by simp)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  exact ⟨Fin.cast (cofactorOrder_length q) i, by simpa [orderedCofactor] using hi⟩

def terminalProfile (q : ℕ → ℤ) : List ℕ :=
  List.ofFn (fun i : Fin 11 => cofactorMagnitude q (orderedCofactor q i) / 128)

private def cofactorCode (j : Fin 11) : ℕ :=
  if j.val = 0 then 1023 else 1023 ^^^ 2 ^ (10 - j.val)

private theorem cofactorCode_eq (j : Fin 11) :
    cofactorCode j = subsetMask (cofactorMask (terminalColumn.symm j)) := by
  revert j
  decide +kernel

/-- Compute the eleven magnitudes once, before sorting or testing them. -/
def cofactorMagnitudes (q : ℕ → ℤ) : List ℕ :=
  (List.finRange 11).map fun j => (q (cofactorCode j)).natAbs

theorem cofactorMagnitudes_eq (q : ℕ → ℤ) :
    cofactorMagnitudes q = (List.finRange 11).map (cofactorMagnitude q) := by
  simp [cofactorMagnitudes, cofactorMagnitude, readDense, cofactorCode_eq]

def normalizedMagnitudes (values : List ℕ) : List ℕ :=
  (values.insertionSort (· ≤ ·)).map (· / 128)

theorem normalizedMagnitudes_eq_terminalProfile (q : ℕ → ℤ) :
    normalizedMagnitudes (cofactorMagnitudes q) = terminalProfile q := by
  rw [normalizedMagnitudes, cofactorMagnitudes_eq,
    ← List.map_insertionSort (r := fun a b => cofactorMagnitude q a ≤ cofactorMagnitude q b)
      (s := (· ≤ ·)) _ _ (by simp)]
  change ((cofactorOrder q).map (cofactorMagnitude q)).map (· / 128) = _
  rw [List.map_map, terminalProfile]
  apply List.ext_getElem
  · simp [cofactorOrder_length]
  · intro i hleft hright
    rw [List.getElem_map, List.getElem_ofFn]
    rfl

/-- Check a claimed index into the already checked list. The divisibility
pass prevents integer division from hiding a changed cofactor magnitude. -/
def checkTerminal (profiles : Array (List ℕ)) (q : ℕ → ℤ) (index : ℕ) : Bool :=
  ((List.finRange 11).all fun j => decide (128 ∣ cofactorMagnitude q j)) &&
    profiles[index]? == some (terminalProfile q)

theorem checkTerminal_sound (profiles : Array (List ℕ)) (q : ℕ → ℤ) (index : ℕ)
    (checked : checkTerminal profiles q index = true) :
    ∃ (weights : Fin 11 → ℕ) (perm : Equiv.Perm (Fin 11)),
      List.ofFn weights ∈ profiles.toList ∧
        ∀ j, (readDense q (cofactorMask (terminalColumn.symm (perm j)))).natAbs = 128 * weights j := by
  obtain ⟨divisibility, matched⟩ := Bool.and_eq_true_iff.mp checked
  let π := Equiv.ofBijective (orderedCofactor q) (orderedCofactor_surjective q).bijective_of_finite
  refine ⟨fun j => cofactorMagnitude q (orderedCofactor q j) / 128, π, ?_, fun j => ?_⟩
  · change terminalProfile q ∈ profiles.toList
    exact Array.mem_toList_iff.mpr (Array.mem_iff_getElem?.mpr ⟨index, eq_of_beq matched⟩)
  · let k := orderedCofactor q j
    have divides : 128 ∣ cofactorMagnitude q k :=
      of_decide_eq_true (List.all_eq_true.mp divisibility k (by simp))
    change cofactorMagnitude q k = 128 * (cofactorMagnitude q k / 128)
    rw [mul_comm, Nat.div_mul_cancel divides]

#assert_trust kernel checkTerminal_sound

end NLA.AC12

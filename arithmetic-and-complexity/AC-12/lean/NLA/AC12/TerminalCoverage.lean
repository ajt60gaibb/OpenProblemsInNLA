import NLA.AC12.Coverage
import NLA.AC12.ProfileExclusion
import Mathlib.Logic.Equiv.Fin.Basic

open Finset

set_option autoImplicit false

namespace NLA.AC12

/-- Interpret the omitted column as a subset of the active coordinates. -/
def cofactorMask (j : Fin 1 ⊕ Fin 10) : Finset (Fin 10) :=
  match j with
  | .inl _ => univ
  | .inr v => univ.erase v

def terminalColumn : (Fin 1 ⊕ Fin 10) ≃ Fin 11 :=
  ((Equiv.refl (Fin 1)).sumCongr (Fin.revPerm (n := 10))).trans finSumFinEquiv

private theorem terminalColumn_inr (j : Fin 10) :
    terminalColumn (Sum.inr j) = suffixIndex (by decide : 10 ≤ 11) j := by
  apply Fin.ext
  change 1 + (Fin.rev j).val = (Fin.rev (Fin.castLE (by decide : 10 ≤ 11) j)).val
  simp only [Fin.val_rev, Fin.val_castLE]
  omega

/-- The concrete terminal coordinates are precisely the original cofactors. -/
theorem cofactors_eq_suffixState (A : Matrix (Fin 11) (Fin 11) ℤ)
    (shape : PositiveBelowDiagonal A) (j : Fin 1 ⊕ Fin 10) :
    cofactors A (terminalColumn j) = suffixState A (by decide : 10 ≤ 11) (cofactorMask j) := by
  let x := terminalColumn j
  let e : { k // k ≠ j } ≃ Fin 10 :=
    (terminalColumn.subtypeEquiv (fun k => by simp [x])).trans (finSuccAboveEquiv x).symm
  have cols (k : { k // k ≠ j }) : x.succAbove (e k) = terminalColumn k.val := by
    exact congrArg Subtype.val ((finSuccAboveEquiv x).apply_symm_apply
      (terminalColumn.subtypeEquiv (fun k => by simp [x]) k))
  have rows (i : Fin 10) : (Fin.rev i).succ = suffixIndex (by decide : 10 ≤ 11) i := by
    apply Fin.ext
    simp [suffixIndex, Fin.val_rev]
    omega
  let B := fun (i : Fin 10) (k : Fin 1 ⊕ Fin 10) => A (suffixIndex (by decide : 10 ≤ 11) i)
    (terminalColumn k)
  have ones (i : Fin 10) (k : Fin 1) : B i (Sum.inl k) = 1 := by
    apply shape
    change k.val < (Fin.rev (Fin.castLE (by decide : 10 ≤ 11) i)).val
    simp only [Fin.val_rev, Fin.val_castLE]
    omega
  calc
    _ = matchingPermanent (A.submatrix Fin.succ x.succAbove) :=
      (matchingPermanent_square _).symm
    _ = matchingPermanent (fun i (k : { k // k ≠ j }) => B i k.val) := by
      symm
      simpa only [B, Matrix.submatrix_apply, rows, cols, Fin.revPerm_apply] using
        (matchingPermanent_reindex (A.submatrix Fin.succ x.succAbove) Fin.revPerm e)
    _ = _ := by
      rw [matchingPermanent_cofactor_eq_profile B ones (by decide) j]
      simp only [B, terminalColumn_inr, Fintype.card_fin, suffixState, cofactorMask,
        show 11 - 10 = 1 by decide]
      unfold activeSuffix
      cases j <;> rfl

/-- A closed replay and verified terminal table imply the original
counterexample. Its terminal test reads only the eleven cofactor coordinates. -/
theorem refute_of_replay
    (layer : (r : ℕ) → Set (Finset (Fin r) → ℤ))
    (initial : (fun _ => 1) ∈ layer 1) (closed : TransitionClosed layer 2029568 10)
    (profiles : List (List ℕ)) (checked : profiles.all (fun w => !checkProfile w 15856) = true)
    (terminal : ∀ q ∈ layer 10,
      ∃ (weights : Fin 11 → ℕ) (perm : Equiv.Perm (Fin 11)),
        List.ofFn weights ∈ profiles ∧
          ∀ j, (q (cofactorMask (terminalColumn.symm (perm j)))).natAbs = 128 * weights j) :
    ¬ OriginalConjecture := by
  apply refute_of_profiles profiles checked
  intro A sign shape bottom hit
  have included : suffixState A (by decide : 10 ≤ 11) ∈ layer 10 :=
    suffixState_mem_of_transitionClosure layer 2029568 10 (by decide) initial closed
      A sign shape bottom hit (by decide) le_rfl
  obtain ⟨weights, perm, mem, quantities⟩ := terminal _ included
  refine ⟨weights, perm, mem, fun j => ?_⟩
  have cofactor := cofactors_eq_suffixState A shape (terminalColumn.symm (perm j))
  rw [Equiv.apply_symm_apply] at cofactor
  rw [cofactor]
  exact quantities j

#assert_trust kernel cofactors_eq_suffixState
#assert_trust kernel refute_of_replay

end NLA.AC12

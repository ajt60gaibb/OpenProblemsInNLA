import NLA.AC12.SuffixCofactors
import NLA.AC12.SuffixStep
import Mathlib.Data.Fin.Rev
import LeanCert.Tactic.Verification

open Finset

set_option autoImplicit false

namespace NLA.AC12

/-- Rows and columns numbered from the bottom/right. Extending the suffix
preserves every old index and appends the newly active one. -/
def suffixIndex {n r : ℕ} (h : r ≤ n) (i : Fin r) : Fin n :=
  (Fin.castLE h i).rev

def activeSuffix {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : r ≤ n) (i j : Fin r) : ℤ :=
  A (suffixIndex h i) (suffixIndex h j)

def suffixState {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : r ≤ n) : Finset (Fin r) → ℤ :=
  minorProfile (n - r) (activeSuffix A h)

def newRowSigns {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : r + 1 ≤ n)
    (j : Option (Fin r)) : ℤ :=
  A (suffixIndex h (Fin.last r)) (suffixIndex h (finSuccEquivLast.symm j))

/-- The suffix of the actual triangular matrix has the abstract extension
shape, including the old rows' forced ones under the new active column. -/
theorem activeSuffix_extend {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : r + 1 ≤ n)
    (shape : PositiveBelowDiagonal A) (i j : Option (Fin r)) :
    activeSuffix A h (finSuccEquivLast.symm i) (finSuccEquivLast.symm j) =
      extendActive (activeSuffix A (by omega : r ≤ n)) (newRowSigns A h) i j := by
  have old (k : Fin r) : suffixIndex h (finSuccEquivLast.symm (some k)) =
      suffixIndex (by omega : r ≤ n) k := by
    rw [finSuccEquivLast_symm_some]
    rfl
  cases i with
  | none => rfl
  | some i =>
      cases j with
      | none =>
          apply shape
          rw [suffixIndex, suffixIndex, finSuccEquivLast_symm_none,
            finSuccEquivLast_symm_some, Fin.rev_lt_rev]
          exact i.isLt
      | some j =>
          change A (suffixIndex h (finSuccEquivLast.symm (some i)))
            (suffixIndex h (finSuccEquivLast.symm (some j))) = _
          rw [old, old]
          rfl

/-- The recursion applies to the profile of every actual triangular suffix.
The subset map converts the newly appended sign into the last bit position. -/
theorem suffixState_extend {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : r + 1 ≤ n)
    (shape : PositiveBelowDiagonal A) (s : Finset (Option (Fin r))) :
    suffixState A h (s.map finSuccEquivLast.symm.toEmbedding) =
      updateProfile (n - (r + 1)) r (suffixState A (by omega : r ≤ n)) (newRowSigns A h) s := by
  rw [suffixState, ← minorProfile_reindex (n - (r + 1)) (activeSuffix A h)
    finSuccEquivLast.symm finSuccEquivLast.symm s]
  simp_rw [activeSuffix_extend A h shape, minorProfile_extend_eq_update]
  have count : n - (r + 1) + 1 = n - r := by omega
  simp only [Fintype.card_fin, count, suffixState]

/-- The normalized bottom row initializes both profile coordinates to one. -/
theorem suffixState_base_of_bottom_ones (A : Matrix (Fin 11) (Fin 11) ℤ)
    (bottom : ∀ j, A (Fin.last 10) j = 1) (s : Finset (Fin 1)) :
    suffixState A (by decide : 1 ≤ 11) s = 1 := by
  have row : activeSuffix A (by decide : 1 ≤ 11) = fun _ _ => (1 : ℤ) := by
    funext i j
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi]
    exact bottom _
  rw [suffixState, row]
  change minorProfile 10 (fun (_i _j : Fin 1) => (1 : ℤ)) s = 1
  have small : ∀ t : Finset (Fin 1), minorProfile 10 (fun (_i _j : Fin 1) => (1 : ℤ)) t = 1 := by
    decide +kernel
  exact small s

/-- The pruning bound applies to the exact stored state in reverse index order. -/
theorem suffixState_pruningBound {n r target : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : r ≤ n) (sign : IsSign A) (shape : PositiveBelowDiagonal A)
    (hit : A.permanent.natAbs = target) :
    (target : ℤ) ≤ pruningBound (n - r) (suffixState A h) := by
  let p := n - r
  have p_r : p + r = n := Nat.sub_add_cancel h
  let e : (Fin p ⊕ Fin r) ≃ Fin n :=
    ((Equiv.refl (Fin p)).sumCongr (Fin.revPerm (n := r))).trans
      (finSumFinEquiv.trans (finCongr p_r))
  have right (i : Fin r) : e (Sum.inr i) = suffixIndex h i := by
    apply Fin.ext
    simp [e, suffixIndex, finSumFinEquiv_apply_right, Fin.val_rev, Fin.revPerm, p]
    omega
  have ones (i : Fin r) (j : Fin p) : A (e (Sum.inr i)) (e (Sum.inl j)) = 1 := by
    apply shape
    change (e (Sum.inl j)).val < (e (Sum.inr i)).val
    simp [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    omega
  have entries (i : Fin p) (j : Fin p ⊕ Fin r) : |A (e (Sum.inl i)) (e j)| ≤ 1 := by
    rcases sign (e (Sum.inl i)) (e j) with he | he <;> simp [he]
  have hbound := matchingPermanent_profileBound (fun i j => A (e i) (e j)) entries ones
  rw [matchingPermanent_reindex A e e, matchingPermanent_square, ← Int.natCast_natAbs, hit] at hbound
  change (target : ℤ) ≤ (p.factorial : ℤ) *
    ∑ s : Finset (Fin r), (p.choose (r - s.card) : ℤ) *
      |minorProfile p (fun i j : Fin r => A (suffixIndex h i) (suffixIndex h j)) s|
  simpa only [Fintype.card_fin, right] using hbound

end NLA.AC12

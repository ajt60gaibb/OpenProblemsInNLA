import NLA.AC12.TerminalCoverage

open Finset

set_option autoImplicit false

namespace NLA.AC12

def relabelProfile {r : ℕ} (q : Finset (Fin r) → ℤ) (π : Equiv.Perm (Fin r)) :
    Finset (Fin r) → ℤ :=
  fun s => q (s.map π.toEmbedding)

theorem relabelProfile_relabelProfile {r : ℕ} (q : Finset (Fin r) → ℤ)
    (π σ : Equiv.Perm (Fin r)) :
    relabelProfile (relabelProfile q σ) π = relabelProfile q (π.trans σ) := by
  funext s
  rw [relabelProfile, relabelProfile, relabelProfile, map_map]
  rfl

theorem pruningBound_relabel {r : ℕ} (p : ℕ) (q : Finset (Fin r) → ℤ)
    (π : Equiv.Perm (Fin r)) : pruningBound p (relabelProfile q π) = pruningBound p q := by
  unfold pruningBound
  congr 1
  apply Fintype.sum_equiv π.finsetCongr
  intro s
  simp [relabelProfile]

/-- Permute the old coordinates while fixing the one appended in this step. -/
def appendPerm {r : ℕ} (π : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) :=
  finSuccEquivLast.trans (π.optionCongr.trans finSuccEquivLast.symm)

theorem appendProfile_relabel {r : ℕ} (m : ℕ) (q : Finset (Fin r) → ℤ)
    (signs : Option (Fin r) → ℤ) (π : Equiv.Perm (Fin r)) :
    appendProfile m (relabelProfile q π) (signs ∘ π.optionCongr) =
      relabelProfile (appendProfile m q signs) (appendPerm π) := by
  funext s
  change updateProfile m r (fun t => q (t.map π.toEmbedding)) (fun j => signs (π.optionCongr j))
    (s.map finSuccEquivLast.toEmbedding) = _
  rw [updateProfile_permute]
  simp only [relabelProfile, appendProfile, map_map]
  congr 1
  ext j
  simp [appendPerm]

/-- A stored table represents every relabeling of each of its entries. -/
def represented {r : ℕ} (table : Set (Finset (Fin r) → ℤ)) : Set (Finset (Fin r) → ℤ) :=
  fun q => ∃ entry ∈ table, ∃ π, q = relabelProfile entry π

theorem represented_of_mem {r : ℕ} {table : Set (Finset (Fin r) → ℤ)}
    {q : Finset (Fin r) → ℤ} (member : q ∈ table) : q ∈ represented table := by
  exact ⟨q, member, Equiv.refl _, by ext s; simp [relabelProfile]⟩

/-- It suffices to check rows in the stored tables. Any relabeling of the
calculated successor may be used as its representative. -/
theorem transitionClosed_represented
    (table : (r : ℕ) → Set (Finset (Fin r) → ℤ)) (target limit : ℕ)
    (successors : ∀ {r : ℕ}, 1 ≤ r → r + 1 ≤ limit →
      ∀ {q}, q ∈ table r → ∀ signs : Option (Fin r) → ℤ,
        (∀ j, signs j = -1 ∨ signs j = 1) →
        (target : ℤ) ≤ pruningBound (11 - (r + 1)) (appendProfile (11 - (r + 1)) q signs) →
        appendProfile (11 - (r + 1)) q signs ∈ represented (table (r + 1))) :
    TransitionClosed (fun r => represented (table r)) target limit := by
  intro r positive below q hq signs hsigns keep
  obtain ⟨entry, member, π, equal⟩ := hq
  subst q
  let original := signs ∘ π.optionCongr.symm
  have restored : original ∘ π.optionCongr = signs := by
    funext j
    exact congrArg signs (π.optionCongr.symm_apply_apply j)
  rw [← restored, appendProfile_relabel] at keep ⊢
  rw [pruningBound_relabel] at keep
  obtain ⟨next, reachable, σ, nextEq⟩ :=
    successors positive below member original (fun j => hsigns _) keep
  refine ⟨next, reachable, (appendPerm π).trans σ, ?_⟩
  rw [nextEq, relabelProfile_relabelProfile]

theorem cofactorMask_map (π : Equiv.Perm (Fin 10)) (j : Fin 1 ⊕ Fin 10) :
    (cofactorMask j).map π.toEmbedding = cofactorMask ((Equiv.refl _).sumCongr π j) := by
  cases j <;> simp [cofactorMask, map_erase]

theorem terminal_represented
    (table : Set (Finset (Fin 10) → ℤ)) (profiles : List (List ℕ))
    (terminal : ∀ q ∈ table,
      ∃ (weights : Fin 11 → ℕ) (perm : Equiv.Perm (Fin 11)),
        List.ofFn weights ∈ profiles ∧
          ∀ j, (q (cofactorMask (terminalColumn.symm (perm j)))).natAbs = 128 * weights j) :
    ∀ q ∈ represented table,
      ∃ (weights : Fin 11 → ℕ) (perm : Equiv.Perm (Fin 11)),
        List.ofFn weights ∈ profiles ∧
          ∀ j, (q (cofactorMask (terminalColumn.symm (perm j)))).natAbs = 128 * weights j := by
  rintro q ⟨entry, member, π, rfl⟩
  obtain ⟨weights, perm, contains, sizes⟩ := terminal entry member
  let physical := terminalColumn.symm.trans (((Equiv.refl (Fin 1)).sumCongr π.symm).trans terminalColumn)
  refine ⟨weights, perm.trans physical, contains, fun j => ?_⟩
  simpa [relabelProfile, cofactorMask_map, physical] using sizes j

#assert_trust kernel transitionClosed_represented
#assert_trust kernel terminal_represented

end NLA.AC12

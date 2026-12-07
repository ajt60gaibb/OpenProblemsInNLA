import NLA.TR28.Coordinate
import NLA.TR28.Limits

/-! The two-mode Dicke tensor is a permutation matrix in every grouped power. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

private abbrev binaryPair : Fin 2 → ℕ := fun _ => 1

private theorem binaryPair_modes : modeCount binaryPair = 2 := by simp [modeCount]

private def pairModes : Fin 2 ≃ Fin (modeCount binaryPair) :=
  finCongr binaryPair_modes.symm

private theorem binaryPair_column (x : TensorIndex (modeCount binaryPair) (Fin 2)) :
    dicke binaryPair x = if x (pairModes 1) = Fin.rev (x (pairModes 0)) then 1 else 0 := by
  classical
  have hc (a : Fin 2) :
      (Finset.univ.filter fun i => x i = a).card =
        (if x (pairModes 0) = a then 1 else 0) + (if x (pairModes 1) = a then 1 else 0) := by
    rw [Finset.card_filter, ← pairModes.sum_comp, Fin.sum_univ_two]
  have hb : ∀ u v : Fin 2,
      (∀ a : Fin 2, ((if u = a then 1 else 0) : ℕ) + (if v = a then 1 else 0) = 1) ↔
        v = Fin.rev u := by decide
  unfold dicke
  simp_rw [hc]
  by_cases h : x (pairModes 1) = Fin.rev (x (pairModes 0))
  · rw [if_pos h, if_pos ((hb _ _).mpr h)]
  · rw [if_neg h, if_neg (mt (hb _ _).mp h)]

/-- Every grouped power of the two-mode Dicke tensor has its full mode dimension as subrank. -/
private theorem binaryPair_restriction (N : ℕ) : CanRestrict binaryPair N (2 ^ N) := by
  classical
  let e : Fin (2 ^ N) ≃ Word 2 N :=
    (Fintype.equivFinOfCardEq (by simp [Word])).symm
  let w (i : Fin (modeCount binaryPair)) (a : Fin (2 ^ N)) : Word 2 N :=
    if i = pairModes 0 then e a else fun j => Fin.rev (e a j)
  refine ⟨fun i a b => if b = w i a then 1 else 0, fun y => ?_⟩
  rw [mapCoordinates_eq, diagonal_eq (pairModes 0)]
  have hne : pairModes 1 ≠ pairModes 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (pairModes.injective h)
  have hc (j : Fin N) :
      dicke binaryPair (fun i => w i (y i) j) =
        if e (y (pairModes 1)) j = e (y (pairModes 0)) j then 1 else 0 := by
    rw [binaryPair_column]
    simp [w, hne, Fin.rev_inj]
  have hd : (∀ j, y j = y (pairModes 0)) ↔ y (pairModes 1) = y (pairModes 0) := by
    constructor
    · exact fun h => h (pairModes 1)
    · intro h j
      obtain ⟨i, rfl⟩ := pairModes.surjective j
      fin_cases i <;> simp_all
  unfold dickePower
  simp_rw [hc]
  by_cases hy : y (pairModes 1) = y (pairModes 0)
  · rw [if_pos (hd.mpr hy)]
    simp [hy]
  · rw [if_neg (mt hd.mp hy)]
    have hn : ¬ ∀ j, e (y (pairModes 1)) j = e (y (pairModes 0)) j :=
      fun h => hy (e.injective (funext h))
    obtain ⟨j, hj⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- The branch with exactly two original modes has the requested finite lower rates. -/
theorem twoMode_lowerRates {n : ℕ} {d : Fin n → ℕ}
    (hn : 2 ≤ n) (hd : ∀ a, 0 < d a) (hk : modeCount d = 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ entropy d - ε ≤ logRate d N := by
  have hn' : n = 2 := by have := modeCount_ge_alphabet hd; omega
  subst n
  have hdall : d = binaryPair := by
    have ht : d 0 + d 1 = 2 := by simpa [modeCount, Fin.sum_univ_two] using hk
    have h₀ := hd 0
    have h₁ := hd 1
    funext a
    fin_cases a <;> dsimp [binaryPair] <;> omega
  subst d
  have hsum : subrank binaryPair 1 = 2 := by
    have hk2 : 2 ≤ modeCount binaryPair := by rw [binaryPair_modes]
    have h₁ := (subrank_isGreatest binaryPair hk2 1).2 (binaryPair_restriction 1)
    have h₂ := canRestrict_le_modeDimension hk2 (subrank_isGreatest binaryPair hk2 1).1
    omega
  have hentropy : entropy binaryPair = Real.log 2 := by
    simp [entropy, proportion, binaryPair_modes]
  refine ⟨1, by decide, ?_⟩
  simp [logRate, hsum, hentropy, hε.le]

end NLA.TR28

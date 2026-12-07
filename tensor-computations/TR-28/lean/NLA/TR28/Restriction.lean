import NLA.TR28.Target

/-! An admissible subrank is positive and bounded by each grouped mode dimension. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- A word with the prescribed occurrence counts exists. -/
theorem exists_dicke_one {n : ℕ} (d : Fin n → ℕ) :
    ∃ x, dicke d x = 1 := by
  classical
  let e : Fin (modeCount d) ≃ Σ a, Fin (d a) :=
    (Fintype.equivFinOfCardEq (by simp [modeCount, Fintype.card_sigma])).symm
  let x (i : Fin (modeCount d)) := (e i).1
  refine ⟨x, if_pos ?_⟩
  intro a
  let f := e.subtypeEquiv (q := fun y => y.1 = a) (fun _ => Iff.rfl)
  let g := Equiv.subtypeSigmaEquiv (fun j => Fin (d j)) (fun j => j = a)
  let : Unique {j : Fin n // j = a} :=
    { default := ⟨a, rfl⟩, uniq := fun j => Subtype.ext j.property }
  let h := Equiv.uniqueSigma (fun j : {j : Fin n // j = a} => Fin (d j.val))
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (f.trans (g.trans h))).trans (Fintype.card_fin _)

/-- Powers have a coefficient equal to one even when a multiplicity is zero. -/
theorem exists_dickePower_one {n : ℕ} (d : Fin n → ℕ) (N : ℕ) :
    ∃ x, dickePower d N x = 1 := by
  obtain ⟨x, hx⟩ := exists_dicke_one d
  exact ⟨fun i _ => x i, by simp [dickePower, hx]⟩

/-- A coefficient of the unit diagonal can be tested by equality in every mode. -/
theorem diagonal_eq {k q : ℕ} (i : Fin k) (y : TensorIndex k (Fin q)) :
    diagonal k q y = if ∀ j, y j = y i then 1 else 0 := by
  classical
  unfold diagonal
  have hprod (a : Fin q) :
      (∏ j, if y j = a then (1 : ℂ) else 0) = if ∀ j, y j = a then 1 else 0 := by
    split_ifs with h
    · simp [h]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp only [hprod]
  rw [Finset.sum_eq_single (y i)]
  · intro a _ ha
    exact if_neg (fun h => ha (h i).symm)
  · simp

/-- Keeping one coefficient equal to one gives an exact one-dimensional restriction. -/
theorem canRestrict_one {n : ℕ} (d : Fin n → ℕ) (N : ℕ) (i : Fin (modeCount d)) :
    CanRestrict d N 1 := by
  classical
  obtain ⟨x, hx⟩ := exists_dickePower_one d N
  refine ⟨fun j _ w => if w = x j then 1 else 0, fun y => ?_⟩
  rw [diagonal_eq i]
  have hdiag : ∀ j, y j = y i := fun _ => Subsingleton.elim _ _
  rw [if_pos hdiag]
  unfold mapCoefficients
  rw [Finset.sum_eq_single x]
  · simp [hx]
  · intro z _ hz
    have hn : ¬ ∀ j, z j = x j := fun h => hz (funext h)
    obtain ⟨j, hj⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  · simp

/-- The tensor-mode flattening bound applies to arbitrary restriction matrices. -/
theorem canRestrict_le_modeDimension {n N q : ℕ} {d : Fin n → ℕ}
    (hk : 2 ≤ modeCount d) (h : CanRestrict d N q) : q ≤ n ^ N := by
  classical
  let i : Fin (modeCount d) := ⟨0, by omega⟩
  let j : Fin (modeCount d) := ⟨1, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; contradiction
  obtain ⟨L, hL⟩ := h
  let G : Matrix (Word n N) (Fin q) ℂ := fun w b =>
    ∑ x, if x i = w then dickePower d N x * ∏ l ∈ Finset.univ.erase i, L l b (x l) else 0
  have heq : L i * G = 1 := by
    apply Matrix.ext
    intro a b
    let y : TensorIndex (modeCount d) (Fin q) := fun l => if l = i then a else b
    have hy : mapCoefficients (dickePower d N) L y = (1 : Matrix (Fin q) (Fin q) ℂ) a b := by
      rw [hL, diagonal_eq i, Matrix.one_apply]
      have ht : (∀ l, y l = y i) ↔ a = b := by
        constructor
        · intro h
          simpa [y, hji, eq_comm] using h j
        · intro h l
          simp [y, h]
      by_cases h : a = b
      · rw [if_pos (ht.mpr h), if_pos h]
      · rw [if_neg (mt ht.mp h), if_neg h]
    rw [← hy]
    change (∑ w, L i a w * ∑ x : TensorIndex (modeCount d) (Word n N),
      if x i = w then dickePower d N x * ∏ l ∈ Finset.univ.erase i, L l b (x l) else 0) = _
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    unfold mapCoefficients
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [y, if_pos rfl]
    rw [mul_left_comm]
    congr 2
    exact Finset.prod_congr rfl (fun l hl => by simp [(Finset.mem_erase.mp hl).1])
  calc
    q = (L i * G).rank := by rw [heq, Matrix.rank_one, Fintype.card_fin]
    _ ≤ (L i).rank := Matrix.rank_mul_le_left _ _
    _ ≤ n ^ N := by
      simpa [Word, Fintype.card_fun] using Matrix.rank_le_card_width (L i)

/-- Every power has an actual greatest admissible natural subrank. -/
theorem subrank_isGreatest {n : ℕ} (d : Fin n → ℕ) (hk : 2 ≤ modeCount d) (N : ℕ) :
    IsGreatest {q | CanRestrict d N q} (subrank d N) := by
  have hne : {q | CanRestrict d N q}.Nonempty := ⟨1, canRestrict_one d N ⟨0, by omega⟩⟩
  have hb : BddAbove {q | CanRestrict d N q} := ⟨n ^ N, fun _ h => canRestrict_le_modeDimension hk h⟩
  exact ⟨Nat.sSup_mem hne hb, fun _ h => le_csSup hb h⟩

end NLA.TR28

import NLA.TR23.Target

namespace NLA.TR23

open scoped BigOperators

noncomputable section

variable {A B C D : Type*}

theorem hasRankLE_coordinateCount [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (T : Coefficients A B C D) : HasRankLE T (Fintype.card (A × B × C × D)) := by
  classical
  let e := (Fintype.equivFin (A × B × C × D)).symm
  let a (j : Fin (Fintype.card (A × B × C × D))) (z : A) :=
    if z = (e j).1 then T (e j) else 0
  let b (j : Fin (Fintype.card (A × B × C × D))) (z : B) : ℂ :=
    if z = (e j).2.1 then 1 else 0
  let c (j : Fin (Fintype.card (A × B × C × D))) (z : C) : ℂ :=
    if z = (e j).2.2.1 then 1 else 0
  let d (j : Fin (Fintype.card (A × B × C × D))) (z : D) : ℂ :=
    if z = (e j).2.2.2 then 1 else 0
  refine ⟨a, b, c, d, fun x => ?_⟩
  have hterm (j : Fin (Fintype.card (A × B × C × D))) :
      a j x.1 * b j x.2.1 * c j x.2.2.1 * d j x.2.2.2 =
        if e j = x then T x else 0 := by
    by_cases h : e j = x
    · simp [a, b, c, d, h]
    · have hn : ¬ (x.1 = (e j).1 ∧ x.2.1 = (e j).2.1 ∧
          x.2.2.1 = (e j).2.2.1 ∧ x.2.2.2 = (e j).2.2.2) := by
        intro hh
        exact h (Prod.ext hh.1 (Prod.ext hh.2.1 (Prod.ext hh.2.2.1 hh.2.2.2))).symm
      simp only [a, b, c, d, if_neg h]
      split_ifs with hA hB hC hD <;> simp
      exact (hn ⟨hA,hB,hC,hD⟩).elim
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp only [← e.eq_symm_apply]
  simp

theorem tensorRank_isLeast [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (T : Coefficients A B C D) :
    IsLeast {r | HasRankLE T r} (tensorRank T) :=
  ⟨Nat.sInf_mem ⟨_, hasRankLE_coordinateCount T⟩, fun _ h => Nat.sInf_le h⟩

theorem rank_le_of_hasRankLE [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {T : Coefficients A B C D} {r : ℕ} (h : HasRankLE T r) :
    tensorRank T ≤ r := (tensorRank_isLeast T).2 h

/-- A matrix obtained by grouping the first pair against the second has rank
bounded by the number of four-mode summands, even with repeated indices. -/
theorem rank_flatten_restrict {I J : Type*} [Fintype J] {T : Coefficients A B C D} {r : ℕ}
    (h : HasRankLE T r) (u : I → A) (v : I → B) (w : J → C) (z : J → D) :
    Matrix.rank (fun i j => T (u i, v i, w j, z j) : Matrix I J ℂ) ≤ r := by
  obtain ⟨a,b,c,d,h⟩ := h
  let X : Matrix I (Fin r) ℂ := fun i l => a l (u i) * b l (v i)
  let Y : Matrix (Fin r) J ℂ := fun l j => c l (w j) * d l (z j)
  have he : (fun i j => T (u i, v i, w j, z j) : Matrix I J ℂ) = X * Y := by
    ext i j
    rw [Matrix.mul_apply]
    refine (h _).trans (Finset.sum_congr rfl (fun _ _ => ?_))
    change _ = _ * (_ * _)
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width X)

end

end NLA.TR23

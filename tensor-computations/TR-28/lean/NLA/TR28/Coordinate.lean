import NLA.TR28.Restriction

/-! Coordinate extraction remains an admissible ordinary restriction. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

theorem dickePower_zero_or_one {n N : ℕ} {d : Fin n → ℕ}
    (x : TensorIndex (modeCount d) (Word n N)) : dickePower d N x = 0 ∨ dickePower d N x = 1 := by
  classical
  by_cases h : ∀ j : Fin N, dicke d (fun i => x i j) = 1
  · exact Or.inr (by simp [dickePower, h])
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hz : dicke d (fun i => x i j) = 0 := by
      unfold dicke at hj ⊢
      split_ifs at hj ⊢ <;> simp_all
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ j) hz)

/-- Selecting basis coordinates with unit indicator matrices gives their actual coefficient. -/
theorem mapCoordinates_eq {k q : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (T : TensorIndex k A → ℂ) (w : Fin k → Fin q → A) (y : TensorIndex k (Fin q)) :
    mapCoefficients T (fun i a b => if b = w i a then 1 else 0) y =
      T (fun i => w i (y i)) := by
  classical
  unfold mapCoefficients
  rw [Finset.sum_eq_single (fun i => w i (y i))]
  · simp
  · intro x _ hx
    have hn : ¬ ∀ i, x i = w i (y i) := fun h => hx (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
  · simp

/-- An induced matching in the full Dicke support yields a unit diagonal. -/
theorem canRestrict_of_matching {n N q : ℕ} {d : Fin n → ℕ}
    (i₀ : Fin (modeCount d)) (edge : Fin q → TensorIndex (modeCount d) (Word n N))
    (hinj : ∀ i, Function.Injective (fun a => edge a i))
    (hone : ∀ a, dickePower d N (edge a) = 1)
    (hfull : ∀ x, dickePower d N x ≠ 0 → (∀ i, ∃ a, edge a i = x i) → ∃ a, edge a = x) :
    CanRestrict d N q := by
  classical
  refine ⟨fun i a w => if w = edge a i then 1 else 0, fun y => ?_⟩
  rw [mapCoordinates_eq, diagonal_eq i₀]
  let x : TensorIndex (modeCount d) (Word n N) := fun i => edge (y i) i
  change dickePower d N x = _
  rcases dickePower_zero_or_one x with hzero | hunit
  · rw [hzero, if_neg]
    intro hy
    have he : x = edge (y i₀) := by
      funext i
      exact congrArg (fun a => edge a i) (hy i)
    rw [he, hone] at hzero
    exact one_ne_zero hzero
  · have hn : dickePower d N x ≠ 0 := hunit ▸ one_ne_zero
    obtain ⟨a, ha⟩ := hfull x hn (fun i => ⟨y i, rfl⟩)
    have hconst (i) : y i = a := (hinj i) (congrFun ha.symm i)
    rw [hunit, if_pos (fun i => (hconst i).trans (hconst i₀).symm)]

end NLA.TR28

import NLA.TR28.CollisionGeometry

/-! Conditional entropy bounds partner counts over the entire original support. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- The exponent per dimension of a rational collision span. -/
def collisionBeta {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  (Real.log (Fintype.card (DickeSupport d) : ℝ) - entropy d) / ((modeCount d - 2 : ℕ) : ℝ)

theorem collisionBeta_nonneg {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    (hd : ∀ a, 0 < d a) : 0 ≤ collisionBeta d :=
  div_nonneg (sub_nonneg.mpr (entropy_le_log_support hk hd)) (by positivity)

theorem collisionBeta_mul {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d) :
    ((modeCount d - 2 : ℕ) : ℝ) * collisionBeta d =
      Real.log (Fintype.card (DickeSupport d) : ℝ) - entropy d := by
  have h : ((modeCount d - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [collisionBeta]
  rw [mul_comm, div_mul_cancel₀ _ h]

/-- Partners of exact span V, with no balancing condition on the partner. -/
def exactSpanWords {n N : ℕ} {d : Fin n → ℕ} (I : Columns d N)
    (V : Submodule ℚ (Fin (modeCount d) → ℚ)) : Finset (Columns d N) := by
  classical
  exact Finset.univ.filter (fun J => collisionSpan I J = V)

/-- The exact-span count is bounded by the unrestricted product of coset-fiber sizes. -/
private theorem exactSpanWords_le_product {n t : ℕ} {d : Fin n → ℕ}
    (I : Columns d (Fintype.card (DickeSupport d) * t))
    (hI : I ∈ balancedSet (DickeSupport d) t)
    (V : Submodule ℚ (Fin (modeCount d) → ℚ)) :
    (exactSpanWords I V).card ≤ ∏ x : DickeSupport d, (cosetFiber tightVector V x).card ^ t := by
  classical
  let R : DickeSupport d → DickeSupport d → Prop := related tightVector V
  have hsub : exactSpanWords I V ⊆ _root_.TR28.allPartners R I := by
    intro J hJ
    have hspan : collisionSpan I J = V := (Finset.mem_filter.mp hJ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    change tightVector (J i) - tightVector (I i) ∈ V
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  exact (Finset.card_le_card hsub).trans_eq
    (_root_.TR28.balanced_partner_count _ _ _ R I (mem_balancedSet.mp hI))

/-- For every possible exact span, the full-support partner count has the desired exponential bound. -/
theorem exactSpanWords_card_le {n t : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    (hd : ∀ a, 0 < d a) (I : Columns d (Fintype.card (DickeSupport d) * t))
    (hI : I ∈ balancedSet (DickeSupport d) t)
    {V : Submodule ℚ (Fin (modeCount d) → ℚ)} (hV : V ∈ possibleCollisionSpans d) :
    ((exactSpanWords I V).card : ℝ) ≤
      Real.exp (((Fintype.card (DickeSupport d) * t : ℕ) : ℝ) *
        (Module.finrank ℚ V : ℝ) * collisionBeta d) := by
  classical
  obtain ⟨_, j, hj⟩ := mem_possibleCollisionSpans hV
  have hs := dicke_fiberLogSum_le hk hd hj
  have hbpos : 0 < ((modeCount d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : fiberLogSum tightVector V ≤
      (Module.finrank ℚ V : ℝ) * (Fintype.card (DickeSupport d) : ℝ) * collisionBeta d := by
    apply (le_of_mul_le_mul_right ?_ hbpos)
    have hsmall : collisionBeta d * ((modeCount d - 2 : ℕ) : ℝ) =
        Real.log (Fintype.card (DickeSupport d) : ℝ) - entropy d :=
      (mul_comm _ _).trans (collisionBeta_mul hk)
    rw [mul_assoc, hsmall]
    exact hs
  let C := ∏ x : DickeSupport d, (cosetFiber tightVector V x).card ^ t
  have hCpos : 0 < (C : ℝ) := by
    exact Nat.cast_pos.mpr (Finset.prod_pos fun x _ => pow_pos (cosetFiber_pos _ _ x) _)
  have hC : Real.log (C : ℝ) = (t : ℝ) * fiberLogSum tightVector V := by
    change Real.log ((∏ x : DickeSupport d, (cosetFiber tightVector V x).card ^ t : ℕ) : ℝ) = _
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow, fiberLogSum, Finset.mul_sum]
    · intro x _
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (cosetFiber_pos _ _ x).ne')
  calc
    ((exactSpanWords I V).card : ℝ) ≤ (C : ℝ) := by exact_mod_cast exactSpanWords_le_product I hI V
    _ = Real.exp (Real.log (C : ℝ)) := (Real.exp_log hCpos).symm
    _ ≤ _ := by
      rw [hC]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (t : ℝ))
      simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h

end NLA.TR28

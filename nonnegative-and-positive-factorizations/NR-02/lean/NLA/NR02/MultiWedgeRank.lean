import NLA.NR02.WedgeRank

namespace NLA.NR02

variable {ι κ α : Type*} [Fintype κ]

/-- Slack matrix with all endpoint choices, retaining duplicate columns. -/
def multiWedgeMatrix (X : Matrix ι κ ℝ) (σ : α → κ → ℝ) :
    Matrix (ι ⊕ (α × Bool)) (κ × (α → Bool)) ℝ :=
  fun i c ↦ Sum.elim (fun j ↦ X j c.1) (fun a ↦ if a.2 = c.2 a.1 then σ a.1 c.1 else 0) i

omit [Fintype κ] in
theorem multiWedgeMatrix_nonneg {X : Matrix ι κ ℝ} {σ : α → κ → ℝ}
    (hX : ∀ i c, 0 ≤ X i c) (hσ : ∀ a c, 0 ≤ σ a c) :
    ∀ i c, 0 ≤ multiWedgeMatrix X σ i c := by
  rintro (i | ⟨a, t⟩) c
  · exact hX i c.1
  · simp [multiWedgeMatrix, apply_ite (fun x : ℝ ↦ 0 ≤ x), hσ]

private theorem nonnegativeRank_multiWedge_fin (X : Matrix ι κ ℝ) (hX : ∀ i c, 0 ≤ X i c) :
    ∀ k (σ : Fin k → κ → ℝ), (∀ a c, 0 ≤ σ a c) → (∀ a, ∃ c, 0 < σ a c) →
      (∀ i a, ∃ c, X i c = 0 ∧ 0 < σ a c) →
      nonnegativeRank (multiWedgeMatrix X σ) = nonnegativeRank X + 2 * k := by
  intro k
  induction k with
  | zero =>
    intro σ hσ _ _
    let row : ι → ι ⊕ (Fin 0 × Bool) := Sum.inl
    let col : κ → κ × (Fin 0 → Bool) := fun c ↦ (c, Fin.elim0)
    have hrow : Function.Surjective row := by
      rintro (i | ⟨a, _⟩)
      · exact ⟨i, rfl⟩
      · exact a.elim0
    have hcol : Function.Surjective col := by
      rintro ⟨c, t⟩
      refine ⟨c, Prod.ext rfl ?_⟩
      funext a
      exact a.elim0
    have hrank := nonnegativeRank_submatrix_of_surjective (multiWedgeMatrix_nonneg hX hσ) hrow hcol
    have heq : (multiWedgeMatrix X σ).submatrix row col = X := rfl
    rw [heq] at hrank
    simpa using hrank.symm
  | succ k ih =>
    intro σ hσ hpos hcompat
    let σ' : Fin k → κ → ℝ := fun a ↦ σ a.castSucc
    let Y := multiWedgeMatrix X σ'
    let tail : κ × (Fin k → Bool) → ℝ := fun c ↦ σ (Fin.last k) c.1
    have hY : ∀ i c, 0 ≤ Y i c := multiWedgeMatrix_nonneg (σ := σ') hX (fun a c ↦ hσ a.castSucc c)
    have htail (c : κ × (Fin k → Bool)) : 0 ≤ tail c := hσ _ _
    have htailPos : ∃ c, 0 < tail c := by
      obtain ⟨c, hc⟩ := hpos (Fin.last k)
      exact ⟨(c, fun _ ↦ false), hc⟩
    have htailCompat : ∀ i, ∃ c, Y i c = 0 ∧ 0 < tail c := by
      rintro (i | ⟨a, t⟩)
      · obtain ⟨c, hzero, hplus⟩ := hcompat i (Fin.last k)
        exact ⟨(c, fun _ ↦ false), hzero, hplus⟩
      · obtain ⟨c, hc⟩ := hpos (Fin.last k)
        refine ⟨(c, fun _ ↦ !t), ?_, hc⟩
        cases t <;> simp [Y, multiWedgeMatrix]
    let row : (ι ⊕ (Fin k × Bool)) ⊕ Bool → ι ⊕ (Fin (k + 1) × Bool) := fun i ↦
      match i with
      | .inl (.inl j) => .inl j
      | .inl (.inr (a, t)) => .inr (a.castSucc, t)
      | .inr t => .inr (Fin.last k, t)
    let col : (κ × (Fin k → Bool)) × Bool → κ × (Fin (k + 1) → Bool) :=
      fun c ↦ (c.1.1, Fin.lastCases c.2 c.1.2)
    have hrow : Function.Surjective row := by
      rintro (i | ⟨a, t⟩)
      · exact ⟨Sum.inl (Sum.inl i), rfl⟩
      · induction a using Fin.lastCases with
        | last => exact ⟨Sum.inr t, rfl⟩
        | cast a => exact ⟨Sum.inl (Sum.inr (a, t)), rfl⟩
    have hcol : Function.Surjective col := by
      rintro ⟨c, t⟩
      refine ⟨((c, fun a ↦ t a.castSucc), t (Fin.last k)), Prod.ext rfl ?_⟩
      funext a
      induction a using Fin.lastCases <;> simp [col]
    have heq : (multiWedgeMatrix X σ).submatrix row col = wedgeMatrix Y tail := by
      ext i c
      rcases i with (i | ⟨a, t⟩) | t <;>
        simp [Matrix.submatrix_apply, multiWedgeMatrix, wedgeMatrix, row, col, Y, σ', tail]
    have hrank := nonnegativeRank_submatrix_of_surjective (multiWedgeMatrix_nonneg hX hσ) hrow hcol
    rw [heq] at hrank
    rw [← hrank, nonnegativeRank_wedgeMatrix hY htail htailPos htailCompat,
      ih σ' (fun a c ↦ hσ a.castSucc c) (fun a ↦ hpos a.castSucc)
        (fun i a ↦ hcompat i a.castSucc)]
    omega

/-- Every omitted facet adds two to the nonnegative rank after the simultaneous wedge.
The original rows need zero witnesses where each corresponding new slack is positive. -/
theorem nonnegativeRank_multiWedgeMatrix [Fintype α]
    {X : Matrix ι κ ℝ} {σ : α → κ → ℝ}
    (hX : ∀ i c, 0 ≤ X i c) (hσ : ∀ a c, 0 ≤ σ a c)
    (hpos : ∀ a, ∃ c, 0 < σ a c) (hcompat : ∀ i a, ∃ c, X i c = 0 ∧ 0 < σ a c) :
    nonnegativeRank (multiWedgeMatrix X σ) = nonnegativeRank X + 2 * Fintype.card α := by
  classical
  let e := (Fintype.equivFin α).symm
  let row : ι ⊕ (Fin (Fintype.card α) × Bool) → ι ⊕ (α × Bool) :=
    Sum.elim Sum.inl (fun a ↦ .inr (e a.1, a.2))
  let col : κ × (Fin (Fintype.card α) → Bool) → κ × (α → Bool) :=
    fun c ↦ (c.1, c.2 ∘ e.symm)
  have hr : Function.Surjective row := by
    rintro (i | ⟨a, t⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (e.symm a, t), by simp [row]⟩
  have hc : Function.Surjective col := by
    rintro ⟨c, t⟩
    exact ⟨(c, t ∘ e), by simp [col, Function.comp_def]⟩
  have heq : (multiWedgeMatrix X σ).submatrix row col = multiWedgeMatrix X (σ ∘ e) := by
    ext i c
    rcases i with i | ⟨a, t⟩ <;> simp [Matrix.submatrix_apply, multiWedgeMatrix, row, col]
  have hrank := nonnegativeRank_submatrix_of_surjective (multiWedgeMatrix_nonneg hX hσ) hr hc
  rw [heq] at hrank
  rw [← hrank]
  exact nonnegativeRank_multiWedge_fin X hX _ _ (fun a c ↦ hσ (e a) c)
    (fun a ↦ hpos (e a)) (fun i a ↦ hcompat i (e a))

/-- Stacking two copies of a simultaneous wedge adds four generators per omitted facet. -/
theorem nonnegativeRank_stack_multiWedgeMatrix [Fintype α]
    {X : Matrix ι κ ℝ} {σ : α → κ → ℝ}
    (hX : ∀ i c, 0 ≤ X i c) (hσ : ∀ a c, 0 ≤ σ a c)
    (hpos : ∀ a, ∃ c, 0 < σ a c) (hzero : ∀ i, ∃ c, X i c = 0)
    (hcompat : ∀ i a, ∃ c, X i c = 0 ∧ 0 < σ a c) :
    nonnegativeRank (stack (multiWedgeMatrix X σ) (multiWedgeMatrix X σ)) =
      nonnegativeRank (stack X X) + 4 * Fintype.card α := by
  classical
  let σ' : α ⊕ α → κ × κ → ℝ := fun a c ↦ Sum.elim (fun i ↦ σ i c.1) (fun i ↦ σ i c.2) a
  have hX' : ∀ i c, 0 ≤ stack X X i c := by
    rintro (i | i) c <;> exact hX _ _
  have hσ' : ∀ a c, 0 ≤ σ' a c := by
    rintro (a | a) c <;> exact hσ _ _
  have hpos' : ∀ a, ∃ c, 0 < σ' a c := by
    rintro (a | a) <;> obtain ⟨c, hc⟩ := hpos a <;> exact ⟨(c, c), hc⟩
  have hcompat' : ∀ i a, ∃ c, stack X X i c = 0 ∧ 0 < σ' a c := by
    rintro (i | i) (a | a)
    · obtain ⟨c, hz, hp⟩ := hcompat i a
      exact ⟨(c, c), hz, hp⟩
    · obtain ⟨c, hz⟩ := hzero i
      obtain ⟨d, hd⟩ := hpos a
      exact ⟨(c, d), hz, hd⟩
    · obtain ⟨c, hz⟩ := hzero i
      obtain ⟨d, hd⟩ := hpos a
      exact ⟨(d, c), hz, hd⟩
    · obtain ⟨c, hz, hp⟩ := hcompat i a
      exact ⟨(c, c), hz, hp⟩
  let row : (ι ⊕ (α × Bool)) ⊕ (ι ⊕ (α × Bool)) → (ι ⊕ ι) ⊕ ((α ⊕ α) × Bool) :=
    fun i ↦ match i with
      | .inl (.inl j) => .inl (.inl j)
      | .inr (.inl j) => .inl (.inr j)
      | .inl (.inr (a, b)) => .inr (.inl a, b)
      | .inr (.inr (a, b)) => .inr (.inr a, b)
  let col : (κ × (α → Bool)) × (κ × (α → Bool)) → (κ × κ) × ((α ⊕ α) → Bool) :=
    fun c ↦ ((c.1.1, c.2.1), Sum.elim c.1.2 c.2.2)
  have hr : Function.Surjective row := by
    rintro ((i | i) | ⟨(a | a), b⟩)
    · exact ⟨.inl (.inl i), rfl⟩
    · exact ⟨.inr (.inl i), rfl⟩
    · exact ⟨.inl (.inr (a, b)), rfl⟩
    · exact ⟨.inr (.inr (a, b)), rfl⟩
  have hc : Function.Surjective col := by
    rintro ⟨⟨c, d⟩, f⟩
    refine ⟨((c, f ∘ Sum.inl), (d, f ∘ Sum.inr)), Prod.ext rfl ?_⟩
    funext a
    cases a <;> rfl
  have he : (multiWedgeMatrix (stack X X) σ').submatrix row col =
      stack (multiWedgeMatrix X σ) (multiWedgeMatrix X σ) := by
    ext i c
    rcases i with (i | ⟨i, j⟩) | (i | ⟨i, j⟩) <;> rfl
  have hrank := nonnegativeRank_submatrix_of_surjective (multiWedgeMatrix_nonneg hX' hσ') hr hc
  rw [he] at hrank
  rw [hrank, nonnegativeRank_multiWedgeMatrix hX' hσ' hpos' hcompat', Fintype.card_sum]
  omega

end NLA.NR02

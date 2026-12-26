import NLA.NR02.GraphUpper
import NLA.NR02.RankClosed
import Mathlib.Topology.Order.DenselyOrdered

namespace NLA.NR02.LiuGraph

open scoped Topology
open Filter Set

/-- Scaled submatrix with the window columns and one isolated star per vertex in the limit. -/
def soloLimitFamily (ε : ℝ) : Matrix Edge (Label ⊕ Vertex) ℝ :=
  fun e c ↦ Sum.elim (fun t ↦ windowBit t e) (fun v ↦ (starBit v e : ℝ) + ε * windowBit 0 e) c

/-- The paired matrix has nine window stacks and stars supported in one block at the limit. -/
def pairLimitFamily (ε : ℝ) : Matrix (Edge ⊕ Edge) ((Label × Label) ⊕ (Vertex ⊕ Vertex)) ℝ :=
  fun e c ↦ match e, c with
    | .inl i, .inl (a, _) => windowBit a i
    | .inr i, .inl (_, b) => windowBit b i
    | .inl i, .inr (.inl v) => (starBit v i : ℝ) + ε * windowBit 0 i
    | .inr i, .inr (.inr v) => (starBit v i : ℝ) + ε * windowBit 0 i
    | .inr i, .inr (.inl _) => ε * windowBit 0 i
    | .inl i, .inr (.inr _) => ε * windowBit 0 i

private theorem continuous_soloLimitFamily : Continuous soloLimitFamily := by
  apply continuous_matrix
  intro i c
  rcases c with t | v
  · exact continuous_const
  · exact continuous_const.add (continuous_id.mul continuous_const)

private theorem continuous_pairLimitFamily : Continuous pairLimitFamily := by
  apply continuous_matrix
  rintro (i | i) (⟨a, b⟩ | (v | v))
  all_goals first
    | exact continuous_const
    | exact continuous_const.add (continuous_id.mul continuous_const)
    | exact continuous_id.mul continuous_const

private theorem soloLimitFamily_factors {ε : ℝ} (hε : 0 < ε) {r : ℕ}
    (h : HasNonnegativeFactorization (matrix ε⁻¹) r) :
    HasNonnegativeFactorization (soloLimitFamily ε) r := by
  let sel : Label ⊕ Vertex → Column := Sum.elim (fun t ↦ (t, none)) (fun v ↦ (0, some v))
  let scale : Label ⊕ Vertex → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ ε)
  have hscale : ∀ c, 0 ≤ scale c := by rintro (t | v) <;> simp [scale, hε.le]
  have heq : soloLimitFamily ε = fun e c ↦ matrix ε⁻¹ e (sel c) * scale c := by
    ext e c
    rcases c with t | v
    · simp [soloLimitFamily, sel, scale, matrix]
    · simp only [soloLimitFamily, matrix, sel, scale, Sum.elim_inr, Option.elim_some]
      field_simp
      ring
  rw [heq]
  exact h.submatrix_mul_columns id sel scale hscale

private theorem pairLimitFamily_factors {ε : ℝ} (hε : 0 < ε) {r : ℕ}
    (h : HasNonnegativeFactorization (stack (matrix ε⁻¹) (matrix ε⁻¹)) r) :
    HasNonnegativeFactorization (pairLimitFamily ε) r := by
  let sel : (Label × Label) ⊕ (Vertex ⊕ Vertex) → Column × Column :=
    fun c ↦ match c with
      | .inl (a, b) => ((a, none), (b, none))
      | .inr (.inl v) => ((0, some v), (0, none))
      | .inr (.inr v) => ((0, none), (0, some v))
  let scale : (Label × Label) ⊕ (Vertex ⊕ Vertex) → ℝ :=
    Sum.elim (fun _ ↦ 1) (fun _ ↦ ε)
  have hscale : ∀ c, 0 ≤ scale c := by rintro (p | v) <;> simp [scale, hε.le]
  have heq : pairLimitFamily ε = fun e c ↦ stack (matrix ε⁻¹) (matrix ε⁻¹) e (sel c) * scale c := by
    ext e c
    rcases e with (i | i) <;> rcases c with (⟨a, b⟩ | (v | v))
    all_goals simp [pairLimitFamily, sel, scale, matrix, stack]
    all_goals field_simp <;> ring
  rw [heq]
  exact h.submatrix_mul_columns id sel scale hscale

private theorem matrix_nonneg (L : ℝ) (hL : 0 ≤ L) : ∀ e c, 0 ≤ matrix L e c := by
  intro e c
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hL (Nat.cast_nonneg _))

/-- The two fixed finite lower bounds at the limit imply exact original ranks 14 and 27
at a common positive parameter exceeding any prescribed bound. -/
theorem exists_exact_ranks_of_limit
    (hsolo : ¬ HasNonnegativeFactorization (soloLimitFamily 0) 13)
    (hpair : ¬ HasNonnegativeFactorization (pairLimitFamily 0) 26) (bound : ℝ) :
    ∃ L : ℝ, bound < L ∧ 0 < L ∧ nonnegativeRank (matrix L) = 14 ∧
      nonnegativeRank (stack (matrix L) (matrix L)) = 27 := by
  have hsoloOpen : IsOpen {ε | ¬ HasNonnegativeFactorization (soloLimitFamily ε) 13} :=
    (isClosed_hasNonnegativeFactorization 13).isOpen_compl.preimage continuous_soloLimitFamily
  have hpairOpen : IsOpen {ε | ¬ HasNonnegativeFactorization (pairLimitFamily ε) 26} :=
    (isClosed_hasNonnegativeFactorization 26).isOpen_compl.preimage continuous_pairLimitFamily
  have hn : {ε | ¬ HasNonnegativeFactorization (soloLimitFamily ε) 13 ∧
      ¬ HasNonnegativeFactorization (pairLimitFamily ε) 26} ∈ 𝓝 (0 : ℝ) :=
    (hsoloOpen.inter hpairOpen).mem_nhds ⟨hsolo, hpair⟩
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ¬ HasNonnegativeFactorization (soloLimitFamily ε) 13 ∧
        ¬ HasNonnegativeFactorization (pairLimitFamily ε) 26 := nhdsWithin_le_nhds hn
  let C := max bound 0 + 1
  have hC : 0 < C := by have := le_max_right bound 0; dsimp [C]; linarith
  have hneighborhood : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < C⁻¹ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hC))
  obtain ⟨ε, hε, hsmall, ha, hb⟩ := (eventually_mem_nhdsWithin.and (hneighborhood.and he)).exists
  have hpos : 0 < ε := hε
  have hL := inv_pos.mpr hpos
  have hbig : C < ε⁻¹ := by
    simpa using (inv_lt_inv₀ (inv_pos.mpr hC) hpos).mpr hsmall
  have hbound : bound < C := by have := le_max_left bound 0; dsimp [C]; linarith
  refine ⟨ε⁻¹, hbound.trans hbig, hL, ?_, ?_⟩
  · apply le_antisymm (nonnegativeRank_matrix_le _ hL.le)
    by_contra! h
    have hfac := (nonnegativeRank_le_iff (matrix_nonneg _ hL.le)).mp (by omega : _ ≤ 13)
    exact ha (soloLimitFamily_factors hpos hfac)
  · apply le_antisymm (nonnegativeRank_stack_matrix_le _ hL.le)
    by_contra! h
    have hnn : ∀ e c, 0 ≤ stack (matrix ε⁻¹) (matrix ε⁻¹) e c := by
      rintro (e | e) c <;> exact matrix_nonneg _ hL.le _ _
    have hfac := (nonnegativeRank_le_iff hnn).mp (by omega : _ ≤ 26)
    exact hb (pairLimitFamily_factors hpos hfac)

end NLA.NR02.LiuGraph

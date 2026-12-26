import NLA.NR02.Definitions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.CardEmbedding

namespace NLA.NR02

open scoped BigOperators

variable {ι κ ρ : Type*}

theorem nonnegativeRank_le {X : Matrix ι κ ℝ} {r : ℕ}
    (h : HasNonnegativeFactorization X r) : nonnegativeRank X ≤ r :=
  Nat.sInf_le h

/-- A factorization indexed by an arbitrary finite type yields the same rank bound. -/
theorem nonnegativeRank_le_card [Fintype ρ] {X : Matrix ι κ ℝ}
    (W : Matrix ι ρ ℝ) (H : Matrix ρ κ ℝ)
    (hW : ∀ i a, 0 ≤ W i a) (hH : ∀ a c, 0 ≤ H a c)
    (hX : ∀ i c, X i c = ∑ a, W i a * H a c) : nonnegativeRank X ≤ Fintype.card ρ := by
  classical
  let e := (Fintype.equivFin ρ).symm
  refine nonnegativeRank_le ⟨fun i a ↦ W i (e a), fun a c ↦ H (e a) c,
    fun i a ↦ hW i (e a), fun a c ↦ hH (e a) c, ?_⟩
  ext i c
  change X i c = ∑ a : Fin (Fintype.card ρ), W i (e a) * H (e a) c
  rw [hX]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

theorem hasNonnegativeFactorization_card [Fintype κ] {X : Matrix ι κ ℝ}
    (hX : ∀ i c, 0 ≤ X i c) : HasNonnegativeFactorization X (Fintype.card κ) := by
  classical
  let e := (Fintype.equivFin κ).symm
  refine ⟨fun i a ↦ X i (e a), fun a c ↦ if e a = c then 1 else 0,
    fun i a ↦ hX i (e a), fun a c ↦ by
      change 0 ≤ (if e a = c then (1 : ℝ) else 0)
      split <;> norm_num, ?_⟩
  ext i c
  change X i c = ∑ a : Fin (Fintype.card κ), X i (e a) * (if e a = c then 1 else 0)
  rw [Fintype.sum_equiv e _ (fun j ↦ X i j * if j = c then 1 else 0)
    (fun _ ↦ rfl)]
  simp

theorem hasNonnegativeFactorization_rank [Fintype κ] {X : Matrix ι κ ℝ}
    (hX : ∀ i c, 0 ≤ X i c) : HasNonnegativeFactorization X (nonnegativeRank X) := by
  exact Nat.sInf_mem (s := {r | HasNonnegativeFactorization X r})
    ⟨_, hasNonnegativeFactorization_card hX⟩

/-- Zero generators pad a factorization to any larger width. -/
theorem HasNonnegativeFactorization.mono {X : Matrix ι κ ℝ} {r s : ℕ}
    (h : HasNonnegativeFactorization X r) (hle : r ≤ s) : HasNonnegativeFactorization X s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨W, H, hW, hH, eq⟩ := h
  let W' : Matrix ι (Fin (r + d)) ℝ := fun i ↦ Fin.addCases (W i) fun _ ↦ 0
  let H' : Matrix (Fin (r + d)) κ ℝ := fun a c ↦ Fin.addCases (fun k ↦ H k c) (fun _ ↦ 0) a
  have hnW (i a) : 0 ≤ W' i a := by
    induction a using Fin.addCases with
    | left a => simpa [W'] using hW i a
    | right a => simp [W']
  have hnH (a c) : 0 ≤ H' a c := by
    induction a using Fin.addCases with
    | left a => simpa [H'] using hH a c
    | right a => simp [H']
  refine ⟨W', H', hnW, hnH, ?_⟩
  ext i c
  change X i c = ∑ a, W' i a * H' a c
  have hentry : X i c = ∑ a, W i a * H a c := congrFun (congrFun eq i) c
  simpa [Fin.sum_univ_add, W', H'] using hentry

theorem nonnegativeRank_le_iff [Fintype κ] {X : Matrix ι κ ℝ} {r : ℕ}
    (hX : ∀ i c, 0 ≤ X i c) : nonnegativeRank X ≤ r ↔ HasNonnegativeFactorization X r :=
  ⟨(hasNonnegativeFactorization_rank hX).mono, nonnegativeRank_le⟩

/-- Rows and columns may be selected and repeated, and each selected column may be
rescaled by a nonnegative scalar. -/
theorem HasNonnegativeFactorization.submatrix_mul_columns {ι' κ' : Type*}
    {X : Matrix ι κ ℝ} {r : ℕ} (h : HasNonnegativeFactorization X r)
    (row : ι' → ι) (col : κ' → κ) (a : κ' → ℝ) (ha : ∀ j, 0 ≤ a j) :
    HasNonnegativeFactorization (ι := ι') (κ := κ') (fun i j ↦ X (row i) (col j) * a j) r := by
  obtain ⟨W, H, hW, hH, eq⟩ := h
  refine ⟨fun i k ↦ W (row i) k, fun k j ↦ H k (col j) * a j,
    fun i k ↦ hW (row i) k, fun k j ↦ mul_nonneg (hH k (col j)) (ha j), ?_⟩
  ext i j
  change X (row i) (col j) * a j = ∑ k, W (row i) k * (H k (col j) * a j)
  have heq : X (row i) (col j) = ∑ k, W (row i) k * H k (col j) :=
    congrFun (congrFun eq (row i)) (col j)
  rw [heq, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_assoc ..)

theorem nonnegativeRank_submatrix_le [Fintype κ] {ι' κ' : Type*} {X : Matrix ι κ ℝ}
    (hX : ∀ i c, 0 ≤ X i c) (row : ι' → ι) (col : κ' → κ) :
    nonnegativeRank (X.submatrix row col) ≤ nonnegativeRank X := by
  apply nonnegativeRank_le
  have h := (hasNonnegativeFactorization_rank hX).submatrix_mul_columns row col
    (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  change HasNonnegativeFactorization (fun i j ↦ X (row i) (col j)) (nonnegativeRank X)
  simpa only [mul_one] using h

/-- Surjective row and column indexing only permutes or repeats existing entries. -/
theorem nonnegativeRank_submatrix_of_surjective [Fintype κ] {ι' κ' : Type*} [Fintype κ']
    {X : Matrix ι κ ℝ} (hX : ∀ i c, 0 ≤ X i c) {row : ι' → ι} {col : κ' → κ}
    (hrow : Function.Surjective row) (hcol : Function.Surjective col) :
    nonnegativeRank (X.submatrix row col) = nonnegativeRank X := by
  classical
  apply le_antisymm (nonnegativeRank_submatrix_le hX row col)
  choose i hi using hrow
  choose j hj using hcol
  have heq : (X.submatrix row col).submatrix i j = X := by
    ext a b
    simp [Matrix.submatrix_apply, hi, hj]
  have h := nonnegativeRank_submatrix_le (X := X.submatrix row col)
    (fun a b ↦ hX (row a) (col b)) i j
  rw [heq] at h
  exact h

/-- Generators whose products vanish can be removed from a factorization. -/
theorem nonnegativeRank_le_card_of_support [Fintype ρ] {X : Matrix ι κ ℝ}
    (W : Matrix ι ρ ℝ) (H : Matrix ρ κ ℝ) (s : Finset ρ)
    (hW : ∀ i a, 0 ≤ W i a) (hH : ∀ a c, 0 ≤ H a c)
    (hX : ∀ i c, X i c = ∑ a, W i a * H a c)
    (hzero : ∀ a ∉ s, ∀ i c, W i a * H a c = 0) : nonnegativeRank X ≤ s.card := by
  classical
  have h := nonnegativeRank_le_card (ρ := s) (X := X)
    (fun i a ↦ W i a) (fun a c ↦ H a c) (fun i a ↦ hW i a) (fun a c ↦ hH a c) ?_
  · simpa using h
  · intro i c
    calc
      X i c = ∑ a, W i a * H a c := hX i c
      _ = ∑ a ∈ s, W i a * H a c :=
        (Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ hzero a ha i c).symm
      _ = ∑ a : s, W i a * H a c := (Finset.sum_coe_sort s (fun a ↦ W i a * H a c)).symm

end NLA.NR02

import Mathlib

/-! Coefficient-space statement for the fixed-block tensor rank of products of W states. -/

noncomputable section

namespace NLA.TR29

/-- A basis coordinate in the ordered modes of every symmetric block. -/
abbrev TensorIndex {k : ℕ} (d : Fin k → ℕ) := (i : Fin k) → Fin (d i) → Bool

/-- Number of occurrences of the second basis vector in a block. -/
def secondCount {d : ℕ} (v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun j => v j = true).card

/-- The coefficient of the product of W states in the standard tensor basis. -/
def wTensor {k : ℕ} (d : Fin k → ℕ) (v : TensorIndex d) : ℂ :=
  ∏ i, if secondCount (v i) = 1 then 1 else 0

/-- The coefficient of a product of powers of one binary vector per block. -/
def powerTensor {k : ℕ} {d : Fin k → ℕ} (a b : Fin k → ℂ)
    (v : TensorIndex d) : ℂ :=
  ∏ i, ∏ j, if v i j = true then b i else a i

/-- An exact unweighted decomposition in the unchanged blocks and all their modes. -/
def HasDecomposition {k : ℕ} (d : Fin k → ℕ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → Fin k → ℂ,
    ∀ v : TensorIndex d, wTensor d v = ∑ l, powerTensor (a l) (b l) v

/-- The value of the rank in the written resolution. -/
def termCount {k : ℕ} (d : Fin k → ℕ) : ℕ :=
  2 ^ (k - 1) * ((∑ i, d i) - 2 * k + 2)

/-- The complete original problem, with its exact value and all quantifiers. -/
def Target : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (d : Fin k → ℕ), (∀ i, 3 ≤ d i) →
    HasDecomposition d (termCount d) ∧
    ∀ r, HasDecomposition d r → termCount d ≤ r

private theorem count_complement {d : ℕ} (v : Fin d → Bool) :
    (Finset.univ.filter fun j => ¬ v j = true).card = d - secondCount v := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j => v j = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold secondCount
  omega

/-- An arbitrary ordered coefficient depends exactly on the number of second basis vectors. -/
theorem powerTensor_eq {k : ℕ} {d : Fin k → ℕ} (a b : Fin k → ℂ) (v : TensorIndex d) :
    powerTensor a b v = ∏ i, a i ^ (d i - secondCount (v i)) * b i ^ secondCount (v i) := by
  classical
  unfold powerTensor
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, count_complement, mul_comm, secondCount]

/-- Every collection of counts in the full box occurs among the ordered coefficients. -/
theorem exists_counts {k : ℕ} {d e : Fin k → ℕ} (he : ∀ i, e i ≤ d i) :
    ∃ v : TensorIndex d, ∀ i, secondCount (v i) = e i := by
  refine ⟨fun i j => decide (j.val < e i), fun i => ?_⟩
  simp [secondCount, Fin.card_filter_val_lt, Nat.min_eq_right (he i)]

end NLA.TR29

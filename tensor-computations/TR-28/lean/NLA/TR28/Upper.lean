import NLA.TR28.Restriction
import NLA.TR28.WordEntropy
import NLA.TR28.DiagonalDimension

/-! The entropy upper bound for arbitrary independently chosen complex restrictions. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- Pair against all columns associated with a finite set of local words. -/
private def columnPairings {A : Type*} {q : ℕ} (L : Matrix (Fin q) A ℂ) (s : Finset A) :
    (Fin q → ℂ) →ₗ[ℂ] (s → ℂ) :=
  { toFun v a := ∑ b, L b a * v b
    map_add' v w := by ext a; simp [mul_add, Finset.sum_add_distrib]
    map_smul' c v := by
      ext a
      change (∑ b, L b a * (c * v b)) = c * ∑ b, L b a * v b
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring) }

private theorem codim_columnPairings {A : Type*} {q : ℕ} (L : Matrix (Fin q) A ℂ) (s : Finset A) :
    q ≤ Module.finrank ℂ (LinearMap.ker (columnPairings L s)) + s.card := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (columnPairings L s)
  have hrange := Submodule.finrank_le (LinearMap.range (columnPairings L s))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrange
  omega

private theorem contract_diagonal {k q : ℕ} (v : Fin k → Fin q → ℂ) :
    (∑ y : TensorIndex k (Fin q), diagonal k q y * ∏ i, v i (y i)) =
      ∑ a, ∏ i, v i a := by
  classical
  simp only [diagonal, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (if b = a then (1 : ℂ) else 0) * v i b)]
  simp [ite_mul, Finset.sum_ite_eq']

private theorem contract_map {k q : ℕ} {A : Type*} [Fintype A]
    (T : TensorIndex k A → ℂ) (L : Fin k → Matrix (Fin q) A ℂ)
    (v : Fin k → Fin q → ℂ) :
    (∑ y : TensorIndex k (Fin q), mapCoefficients T L y * ∏ i, v i (y i)) =
      ∑ x, T x * ∏ i, ∑ b, L i b (x i) * v i b := by
  classical
  simp only [mapCoefficients, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => L i b (x i) * v i b)]

/-- Each grouped-mode cheap word permits at most one contribution to the rank bound. -/
theorem canRestrict_le_cheapWords {n N q : ℕ} {d : Fin n → ℕ}
    (hk : 2 ≤ modeCount d) (h : CanRestrict d N q) :
    q ≤ modeCount d * (cheapWords d N).card := by
  classical
  obtain ⟨L, hL⟩ := h
  let s := cheapWords d N
  let U (i : Fin (modeCount d)) := LinearMap.ker (columnPairings (L i) s)
  have hc (i : Fin (modeCount d)) : q ≤ Module.finrank ℂ (U i) + s.card :=
    codim_columnPairings (L i) s
  have hvanish (v : Fin (modeCount d) → Fin q → ℂ) (hv : ∀ i, v i ∈ U i) :
      (∑ a, ∏ i, v i a) = 0 := by
    rw [← contract_diagonal v]
    simp_rw [← hL]
    rw [contract_map]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : dickePower d N x = 0
    · simp [hx]
    · obtain ⟨i, hi⟩ := exists_cheap_mode (by omega) x hx
      let a : s := ⟨x i, hi⟩
      have hzi : (∑ b, L i b (x i) * v i b) = 0 :=
        congrFun (LinearMap.mem_ker.mp (hv i)) a
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzi, mul_zero]
  have hbound := diagonal_dimension_bound hk U (fun _ => s.card) hc hvanish
  simpa [s] using hbound

/-- The all-powers entropy upper bound for every admissible ordinary subrank. -/
theorem canRestrict_le_exp {n N q : ℕ} {d : Fin n → ℕ}
    (hk : 2 ≤ modeCount d) (hd : ∀ a, 0 < d a) (h : CanRestrict d N q) :
    (q : ℝ) ≤ (modeCount d : ℝ) * Real.exp ((N : ℝ) * entropy d) := by
  calc
    (q : ℝ) ≤ (modeCount d : ℝ) * ((cheapWords d N).card : ℝ) := by
      exact_mod_cast canRestrict_le_cheapWords hk h
    _ ≤ _ := mul_le_mul_of_nonneg_left (cheapWords_card_le (by omega) hd) (by positivity)

end NLA.TR28

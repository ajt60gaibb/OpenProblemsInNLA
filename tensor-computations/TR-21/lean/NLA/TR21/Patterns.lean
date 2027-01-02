import NLA.TR21.DyadicNet
import NLA.TR21.GroupTail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-! The weighted union bound for the visible dyadic coordinate patterns. -/

open scoped BigOperators
open Finset MeasureTheory

namespace NLA.Statements.TR21

/-- A visible coordinate is either zero or has one level and one sign. -/
abbrev Pattern (P : Type*) (k : ℕ) := P → Option (Fin (k + 1) × Bool)

noncomputable def positionWeight (L k : ℕ) (c : Option (Fin (k + 1) × Bool)) : ℝ :=
  match c with
  | none => 1
  | some (l, _) => (1 / 16 : ℝ) ^ (L + 1 - l.val)

noncomputable def patternWeight {P : Type*} [Fintype P] (L k : ℕ)
    (p : Pattern P k) : ℝ :=
  ∏ i : P, positionWeight L k (p i)

theorem positionWeight_pos (L k : ℕ) (c : Option (Fin (k + 1) × Bool)) :
    0 < positionWeight L k c := by
  cases c <;> simp only [positionWeight] <;> positivity

theorem patternWeight_pos {P : Type*} [Fintype P] (L k : ℕ) (p : Pattern P k) :
    0 < patternWeight L k p :=
  prod_pos fun _ _ ↦ positionWeight_pos _ _ _

private theorem sum_geometric_pow_le (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q < 1) (k : ℕ) :
    ∑ l : Fin (k + 1), q ^ l.val ≤ (1 - q)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range]
  have hsum := summable_geometric_of_lt_one h₀ h₁
  rw [← tsum_geometric_of_lt_one h₀ h₁]
  exact hsum.sum_le_tsum _ (fun l _ ↦ pow_nonneg h₀ l)

theorem sum_patternWeight_le {P : Type*} [Fintype P] [DecidableEq P] (L k : ℕ) (hk : k ≤ L) :
    ∑ p : Pattern P k, patternWeight L k p ≤
      Real.exp (3 * (Fintype.card P : ℝ) * (1 / 16 : ℝ) ^ (L + 1 - k)) := by
  classical
  let q : ℝ := 1 / 16
  let m : ℕ := L + 1 - k
  have hgeom : (∑ l : Fin (k + 1), q ^ (L + 1 - l.val)) ≤ (16 / 15 : ℝ) * q ^ m := by
    rw [← Equiv.sum_comp Fin.revPerm]
    calc
      _ = ∑ l : Fin (k + 1), q ^ l.val * q ^ m := by
        apply sum_congr rfl
        intro l _
        rw [← pow_add]
        congr 1
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_geometric_pow_le q (by norm_num [q]) (by norm_num [q]) k).trans_eq
            (by dsimp [q]; norm_num))
          (by positivity)
  have hcount : (∑ p : Pattern P k, patternWeight L k p) =
      ∏ _ : P, (1 + 2 * ∑ l : Fin (k + 1), q ^ (L + 1 - l.val)) := by
    unfold patternWeight
    rw [← Fintype.prod_sum (κ := fun _ : P ↦ Option (Fin (k + 1) × Bool))
      (fun _ c ↦ positionWeight L k c)]
    apply prod_congr rfl
    intro i _
    simp [Fintype.sum_option, Fintype.sum_prod_type, positionWeight, q, mul_sum, two_mul]
  rw [hcount]
  calc
    _ ≤ ∏ _ : P, Real.exp (2 * ∑ l : Fin (k + 1), q ^ (L + 1 - l.val)) := by
        apply prod_le_prod (fun _ _ ↦ by positivity)
        intro i _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = Real.exp (2 * (Fintype.card P : ℝ) * ∑ l : Fin (k + 1), q ^ (L + 1 - l.val)) := by
        rw [← Real.exp_sum, sum_const, card_univ, nsmul_eq_mul]
        ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        change 2 * (Fintype.card P : ℝ) * _ ≤ 3 * (Fintype.card P : ℝ) * q ^ m
        refine (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans ?_
        nlinarith [show 0 ≤ (Fintype.card P : ℝ) * q ^ m by positivity]

/-- A union bound that charges an event by the weight of its pattern. -/
theorem measureReal_iUnion_le_of_weight {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : A → Set Ω) (w : A → ℝ) {K δ : ℝ}
    (hw : ∑ a, w a ≤ K) (hδ : 0 ≤ δ) (hE : ∀ a, μ.real (E a) ≤ δ * w a) :
    μ.real (⋃ a, E a) ≤ δ * K := by
  refine (measureReal_iUnion_fintype_le E).trans ((sum_le_sum (fun a _ ↦ hE a)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hw hδ

/-- Simultaneously control all the finite signed patterns at a fixed level
and deterministic scale. The coefficient family can be any family determined
by those visible patterns. -/
theorem measure_bad_patterns_le {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι]
    (L k : ℕ) (hk : k ≤ L) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : SymmetricLaw μ) (hsecond : Integrable (fun z : ℝ ↦ z ^ 2) μ)
    {u : ℝ} (hu : 0 < u) (a : Pattern P k → ι → ℝ) (v : ℝ)
    {D A : ℝ} (hD : (Fintype.card P : ℝ) ≤ D)
    (hA : (Real.cosh ((L + 1 - k : ℕ) : ℝ) - 1) / (((L + 1 - k : ℕ) : ℝ) * u) ≤ A) :
    let m : ℝ := (L + 1 - k : ℕ)
    let K : ℝ := 3 * D * (1 / 16 : ℝ) ^ (L + 1 - k)
    (Measure.pi (fun _ : ι ↦ μ)).real
      (⋃ p : Pattern P k, {z |
        A * (∑ i, (a p i) ^ 2 * ∫ y, y ^ 2 ∂μ) +
            (u / m) * (K + v - Real.log (patternWeight L k p))
          < |∑ i, clipAt u (a p i * z i)|}) ≤ 2 * Real.exp (-v) := by
  classical
  dsimp only
  let m : ℝ := (L + 1 - k : ℕ)
  have hm : 0 < m := Nat.cast_pos.mpr (by omega)
  let K : ℝ := 3 * D * (1 / 16 : ℝ) ^ (L + 1 - k)
  let E (p : Pattern P k) := {z : ι → ℝ |
    A * (∑ i, (a p i) ^ 2 * ∫ y, y ^ 2 ∂μ) +
        (u / m) * (K + v - Real.log (patternWeight L k p))
      < |∑ i, clipAt u (a p i * z i)|}
  change (Measure.pi (fun _ : ι ↦ μ)).real (⋃ p, E p) ≤ _
  have htail (p : Pattern P k) :
      (Measure.pi (fun _ : ι ↦ μ)).real (E p) ≤
        (2 * Real.exp (-v - K)) * patternWeight L k p := by
    refine (measure_group_tail_le hμ hu hm hA (a p) _ hsecond).trans_eq ?_
    rw [show -(K + v - Real.log (patternWeight L k p)) =
      -v - K + Real.log (patternWeight L k p) by ring, Real.exp_add,
      Real.exp_log (patternWeight_pos L k p), mul_assoc]
  have hw : ∑ p : Pattern P k, patternWeight L k p ≤ Real.exp K := by
    refine (sum_patternWeight_le L k hk).trans ?_
    unfold K
    gcongr
  refine (measureReal_iUnion_le_of_weight _ E _ hw
    (by positivity) htail).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, sub_add_cancel]

end NLA.Statements.TR21

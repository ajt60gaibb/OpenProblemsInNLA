import NLA.TR21.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.Compact

/-! Deterministic tensor inequalities for the TR-21 comparison. -/

open scoped BigOperators
open Finset MeasureTheory

namespace NLA.Statements.TR21

variable {r : ℕ} {n : Fin r → ℕ}

abbrev ModeVectors (n : Fin r → ℕ) := (j : Fin r) → Fin (n j) → ℝ

/-- Tuples of vectors from the Euclidean unit balls. -/
def BallVectors (x : ModeVectors n) : Prop :=
  ∀ j, (∑ a, (x j a) ^ 2) ≤ 1

theorem UnitVectors.ball {x : ModeVectors n} (hx : UnitVectors x) : BallVectors x :=
  fun j ↦ (hx j).le

theorem BallVectors.abs_apply_le_one {x : ModeVectors n} (hx : BallVectors x)
    (j : Fin r) (a : Fin (n j)) : |x j a| ≤ 1 := by
  have h := (single_le_sum (fun b _ ↦ sq_nonneg (x j b)) (mem_univ a)).trans (hx j)
  nlinarith [sq_abs (x j a), abs_nonneg (x j a)]

def coordinateVector {m : ℕ} (a : Fin m) (b : Fin m) : ℝ :=
  if b = a then 1 else 0

@[simp] theorem sum_sq_coordinateVector {m : ℕ} (a : Fin m) :
    (∑ b, coordinateVector a b ^ 2) = 1 := by
  classical
  rw [sum_eq_single a]
  · simp [coordinateVector]
  · intro b _ hb
    simp [coordinateVector, hb]
  · simp

private theorem exists_unitVectors (hn : ∀ j, 0 < n j) :
    ∃ x : ModeVectors n, UnitVectors x :=
  ⟨fun j ↦ coordinateVector ⟨0, hn j⟩, fun j ↦ sum_sq_coordinateVector ⟨0, hn j⟩⟩

private theorem abs_prod_apply_le_one {x : ModeVectors n} (hx : BallVectors x)
    (i : TensorIndex r n) : |∏ j, x j (i j)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hx.abs_apply_le_one j (i j))

theorem abs_contraction_le_sum_abs (t : Tensor r n) {x : ModeVectors n}
    (hx : BallVectors x) : |Contraction t x| ≤ ∑ i, |t i| := by
  unfold Contraction
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_apply_le_one hx i)

private theorem contractionValues_bddAbove (t : Tensor r n) :
    BddAbove {y : ℝ | ∃ x : ModeVectors n, UnitVectors x ∧ y = |Contraction t x|} := by
  refine ⟨∑ i, |t i|, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact abs_contraction_le_sum_abs t hx.ball

theorem abs_contraction_le_injectiveNorm (t : Tensor r n) {x : ModeVectors n}
    (hx : UnitVectors x) : |Contraction t x| ≤ InjectiveNorm t :=
  le_csSup (contractionValues_bddAbove t) ⟨x, hx, rfl⟩

theorem injectiveNorm_le (hn : ∀ j, 0 < n j) {t : Tensor r n} {bound : ℝ}
    (h : ∀ x, UnitVectors x → |Contraction t x| ≤ bound) : InjectiveNorm t ≤ bound := by
  obtain ⟨x, hx⟩ := exists_unitVectors hn
  unfold InjectiveNorm
  refine csSup_le ⟨|Contraction t x|, x, hx, rfl⟩ ?_
  rintro y ⟨v, hv, rfl⟩
  exact h v hv

theorem injectiveNorm_nonneg (hn : ∀ j, 0 < n j) (t : Tensor r n) : 0 ≤ InjectiveNorm t := by
  obtain ⟨x, hx⟩ := exists_unitVectors hn
  exact (abs_nonneg _).trans (abs_contraction_le_injectiveNorm t hx)

theorem injectiveNorm_le_sum_abs (hn : ∀ j, 0 < n j) (t : Tensor r n) :
    InjectiveNorm t ≤ ∑ i, |t i| :=
  injectiveNorm_le hn fun _ hx ↦ abs_contraction_le_sum_abs t hx.ball

theorem contraction_sub (t u : Tensor r n) (x : ModeVectors n) :
    Contraction (t - u) x = Contraction t x - Contraction u x := by
  simp only [Contraction, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem contraction_add (t u : Tensor r n) (x : ModeVectors n) :
    Contraction (t + u) x = Contraction t x + Contraction u x := by
  simp only [Contraction, Pi.add_apply, add_mul, sum_add_distrib]

theorem injectiveNorm_add_le (hn : ∀ j, 0 < n j) (t u : Tensor r n) :
    InjectiveNorm (t + u) ≤ InjectiveNorm t + InjectiveNorm u := by
  apply injectiveNorm_le hn
  intro x hx
  rw [contraction_add]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_contraction_le_injectiveNorm t hx) (abs_contraction_le_injectiveNorm u hx))

/-- The contraction is tested on the unit balls as well as on the unit spheres. -/
theorem abs_contraction_le_injectiveNorm_of_ball (hn : ∀ j, 0 < n j)
    (t : Tensor r n) {x : ModeVectors n} (hx : BallVectors x) :
    |Contraction t x| ≤ InjectiveNorm t := by
  classical
  let d (j : Fin r) := Real.sqrt (∑ a, (x j a) ^ 2)
  have hd0 (j : Fin r) : 0 ≤ d j := Real.sqrt_nonneg _
  have hd1 (j : Fin r) : d j ≤ 1 := (Real.sqrt_le_sqrt (hx j)).trans_eq Real.sqrt_one
  let y (j : Fin r) (a : Fin (n j)) :=
    if d j = 0 then coordinateVector ⟨0, hn j⟩ a else x j a / d j
  have hy (j : Fin r) : (∑ a, y j a ^ 2) = 1 := by
    by_cases h : d j = 0
    · simp [y, h]
    · have hsq : d j ^ 2 = ∑ a, (x j a) ^ 2 :=
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp only [y, h, if_false, div_pow, ← sum_div, ← hsq]
      exact div_self (pow_ne_zero _ h)
  have hxy (j : Fin r) (a : Fin (n j)) : x j a = d j * y j a := by
    by_cases h : d j = 0
    · have hsum : (∑ b, (x j b) ^ 2) = 0 := Real.sqrt_eq_zero (sum_nonneg fun _ _ ↦ sq_nonneg _) |>.mp h
      have hentry := single_le_sum (fun b _ ↦ sq_nonneg (x j b)) (mem_univ a)
      simp only [h, zero_mul]
      nlinarith
    · simp [y, h, mul_comm (d j)]
  have hc : Contraction t x = (∏ j, d j) * Contraction t y := by
    simp only [Contraction, mul_sum]
    apply sum_congr rfl
    intro i _
    simp_rw [hxy, prod_mul_distrib]
    ring
  rw [hc, abs_mul, abs_of_nonneg (prod_nonneg fun j _ ↦ hd0 j)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one (fun j _ ↦ hd0 j) (fun j _ ↦ hd1 j))).trans
    (abs_contraction_le_injectiveNorm t hy)

/-- The injective norm is continuous in the finite tensor entries. -/
theorem continuous_injectiveNorm :
    Continuous (InjectiveNorm (r := r) (n := n)) := by
  let f : Tensor r n → ModeVectors n → ℝ := fun t x ↦ |Contraction t x|
  have hc : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry Contraction
    fun_prop
  have hk : IsCompact {x : ModeVectors n | UnitVectors x} := by
    let K (j : Fin r) : Set (Fin (n j) → ℝ) :=
      {y | (∑ a, (y a) ^ 2) = 1}
    have hclosed : IsClosed {x : ModeVectors n | UnitVectors x} := by
      have hK : {x : ModeVectors n | UnitVectors x} = Set.pi Set.univ K := by
        ext x
        simp [UnitVectors, K, Set.mem_pi]
      rw [hK]
      exact isClosed_set_pi fun j _ ↦ isClosed_eq (by fun_prop) continuous_const
    refine (isCompact_univ_pi fun j ↦ isCompact_univ_pi
      fun _ : Fin (n j) ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
    exact fun j a ↦ abs_le.mp (UnitVectors.ball hx |>.abs_apply_le_one j a)
  have h := hk.continuous_sSup (f := f) hc
  convert h using 1
  funext t
  unfold InjectiveNorm
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, f]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

end NLA.Statements.TR21

import Mathlib

open Matrix
open scoped BigOperators

namespace AV01

def SolutionSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∀ i, (A *ᵥ x) i + |x i| = b i}

def Fits {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) : Prop :=
  ∀ i, if s i then 0 ≤ x i else x i ≤ 0

/-- A closed orthant contains at most one solution whenever the total solution set is finite. -/
theorem unique_in_orthant_of_finite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (s : Fin n → Bool) (hF : (SolutionSet A b).Finite)
    {x y : Fin n → ℝ} (hx : x ∈ SolutionSet A b) (hy : y ∈ SolutionSet A b)
    (hsx : Fits s x) (hsy : Fits s y) : x = y := by
  classical
  by_contra hxy
  have hi : ∃ i, x i ≠ y i := by
    by_contra hh
    push Not at hh
    exact hxy (funext hh)
  obtain ⟨i, hi⟩ := hi
  let f (t : ℝ) := t • x + (1-t) • y
  have hInj : Function.Injective f := by
    intro u v huv
    have heq := congrFun huv i
    change u * x i + (1-u) * y i = v * x i + (1-v) * y i at heq
    have hz : (u-v) * (x i-y i) = 0 := by nlinarith [heq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hi))
  have hsub : f '' Set.Icc (0 : ℝ) 1 ⊆ SolutionSet A b := by
    rintro z ⟨t, ht, rfl⟩ j
    have hjx := hx j
    have hjy := hy j
    have hax := hsx j
    have hay := hsy j
    have hm : (A *ᵥ f t) j = t * (A *ᵥ x) j + (1-t) * (A *ᵥ y) j := by
      simp [f, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    change (A *ᵥ f t) j + |t * x j + (1-t) * y j| = b j
    change (A *ᵥ x) j + |x j| = b j at hjx
    change (A *ᵥ y) j + |y j| = b j at hjy
    rw [hm]
    cases hh : s j with
    | false =>
        simp only [hh, Bool.false_eq_true, ite_false] at hax hay
        have htxy : t * x j + (1-t) * y j ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.1 hax)
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hay)
        rw [abs_of_nonpos htxy]
        rw [abs_of_nonpos hax] at hjx
        rw [abs_of_nonpos hay] at hjy
        linear_combination t * hjx + (1-t) * hjy
    | true =>
        simp only [hh, ite_true] at hax hay
        have htxy : 0 ≤ t * x j + (1-t) * y j :=
          add_nonneg (mul_nonneg ht.1 hax) (mul_nonneg (sub_nonneg.mpr ht.2) hay)
        rw [abs_of_nonneg htxy]
        rw [abs_of_nonneg hax] at hjx
        rw [abs_of_nonneg hay] at hjy
        linear_combination t * hjx + (1-t) * hjy
  exact ((Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).image hInj.injOn) (hF.subset hsub)

noncomputable def signMap {n : ℕ} (x : Fin n → ℝ) : Fin n → Bool := by
  classical
  exact fun i => decide (0 ≤ x i)

theorem fits_signMap {n : ℕ} (x : Fin n → ℝ) : Fits (signMap x) x := by
  classical
  intro i
  by_cases h : 0 ≤ x i
  · simp [signMap, h]
  · simp [signMap, h, le_of_lt (lt_of_not_ge h)]

theorem injective_signMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (hF : (SolutionSet A b).Finite) :
    Function.Injective (fun x : SolutionSet A b => signMap x.1) := by
  intro x y hxy
  apply Subtype.ext
  apply unique_in_orthant_of_finite A b (signMap x.1) hF x.2 y.2 (fits_signMap x.1)
  change signMap x.1 = signMap y.1 at hxy
  rw [hxy]
  exact fits_signMap y.1

/-- A finite solution set has at most as many elements as the sign cube. -/
theorem finite_solution_count_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (hF : (SolutionSet A b).Finite) :
    Nat.card (SolutionSet A b) ≤ 2 ^ n := by
  classical
  simpa [Nat.card_fun] using
    Nat.card_le_card_of_injective (fun x : SolutionSet A b => signMap x.1)
      (injective_signMap A b hF)

/-- Attaining the finite maximum forces every closed orthant to have a solution. -/
theorem unique_in_each_orthant_of_maximal_count {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (hF : (SolutionSet A b).Finite)
    (hcount : Nat.card (SolutionSet A b) = 2 ^ n) (s : Fin n → Bool) :
    ∃! x, x ∈ SolutionSet A b ∧ Fits s x := by
  classical
  let sign (x : SolutionSet A b) := signMap x.1
  have hcard : Nat.card (SolutionSet A b) = Nat.card (Fin n → Bool) := by
    simpa [Nat.card_fun] using hcount
  obtain ⟨x, hx⟩ :=
    ((Nat.bijective_iff_injective_and_card sign).2 ⟨injective_signMap A b hF, hcard⟩).2 s
  have hxs : Fits s x.1 := hx ▸ fits_signMap x.1
  exact ⟨x.1, ⟨x.2,hxs⟩, fun y hy => unique_in_orthant_of_finite A b s hF hy.1 x.2 hy.2 hxs⟩

#print axioms unique_in_orthant_of_finite
#print axioms finite_solution_count_le
#print axioms unique_in_each_orthant_of_maximal_count

end AV01

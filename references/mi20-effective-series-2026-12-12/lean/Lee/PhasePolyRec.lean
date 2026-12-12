import Lee.PhaseDef

/-!
Symmetric power sums in the two roots of a quadratic.  The recurrence
avoids any choice of root or division at coincident roots.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Polynomial

variable {R : Type} [CommRing R] [Nontrivial R]

/-- At `z = x + y`, `Q = x*y` this polynomial is `x^m + y^m`. -/
def rootSum (Q : R) : ℕ → Polynomial R
  | 0 => C 2
  | 1 => X
  | m + 2 => X * rootSum Q (m+1) - C Q * rootSum Q m

theorem rootSum_degree (Q : R) (m : ℕ) : (rootSum Q m).natDegree ≤ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [rootSum]
  | one => simp [rootSum]
  | more m h₁ h₂ =>
    rw [rootSum]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega
    · exact (natDegree_C_mul_le _ _).trans (h₁.trans (by omega))

theorem rootSum_top (Q : R) (m : ℕ) :
    (rootSum Q m).coeff m = if m = 0 then 2 else 1 := by
  induction m with
  | zero => simp [rootSum]
  | succ m hm =>
    cases m with
    | zero => simp [rootSum]
    | succ m =>
      rw [rootSum, coeff_sub, coeff_X_mul, hm, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (show (rootSum Q m).natDegree < m + 2 from
          lt_of_le_of_lt (rootSum_degree Q m) (by omega))]
      simp

omit [Nontrivial R] in
theorem rootSum_eval (Q : R) (f : R →+* ℂ) (x y : ℂ) (hQ : f Q = x*y) (m : ℕ) :
    ((rootSum Q m).map f).eval (x+y) = x^m + y^m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [rootSum, show (2 : R) = 1+1 from by norm_num]
  | one => simp [rootSum]
  | more m h₁ h₂ =>
    rw [rootSum, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_X, map_C,
      eval_sub, eval_mul, eval_mul, eval_C, eval_X, hQ, h₁, h₂]
    ring

end Lee.Phase

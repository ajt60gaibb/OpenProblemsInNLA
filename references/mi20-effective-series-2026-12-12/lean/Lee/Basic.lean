import Solution

/-!
The unrestricted Lee constant, defined on all finite complex square matrices
using the MI-20 definitions. The sharp bound also covers zero denominators.
-/

set_option autoImplicit false
noncomputable section
open NLA.MI20

namespace Lee

abbrev Tuple (m n : ℕ) := Fin m → Matrix (Fin n) (Fin n) ℂ

variable {m n : ℕ} {p C : ℝ}

def num (p : ℝ) (A : Tuple m n) := schattenNorm p (∑ i, A i)

def den (p : ℝ) (A : Tuple m n) := schattenNorm p (∑ i, matrixAbs (A i))

/-- The quotient is assigned zero when the denominator vanishes. -/
def ratio (p : ℝ) (A : Tuple m n) := num p A / den p A

def values (m : ℕ) (p : ℝ) : Set ℝ := {x | ∃ (n : ℕ) (A : Tuple m n), x = ratio p A}

def sharp (m : ℕ) (p : ℝ) := sSup (values m p)

theorem mem_values (p : ℝ) (A : Tuple m n) : ratio p A ∈ values m p := ⟨n,A,rfl⟩

theorem values_nonempty (m : ℕ) (p : ℝ) : (values m p).Nonempty :=
  ⟨_, mem_values p (0 : Tuple m 1)⟩

theorem num_nonneg (p : ℝ) (A : Tuple m n) : 0 ≤ num p A :=
  NLA.MI20.Internal.schattenNorm_nonneg _ _

theorem den_nonneg (p : ℝ) (A : Tuple m n) : 0 ≤ den p A :=
  NLA.MI20.Internal.schattenNorm_nonneg _ _

theorem ratio_nonneg (p : ℝ) (A : Tuple m n) : 0 ≤ ratio p A :=
  div_nonneg (num_nonneg _ _) (den_nonneg _ _)

theorem ratio_le_of_bound (A : Tuple m n) (hc : 0 ≤ C) (h : num p A ≤ C * den p A) :
    ratio p A ≤ C := by
  rcases (den_nonneg p A).eq_or_lt with he|hl
  · simpa [ratio, ← he] using hc
  · exact (div_le_iff₀ hl).mpr h

theorem sharp_le (hc : 0 ≤ C) (h : ∀ {n : ℕ} (A : Tuple m n), num p A ≤ C * den p A) :
    sharp m p ≤ C := by
  refine csSup_le (values_nonempty _ _) ?_
  rintro _ ⟨n,A,rfl⟩
  exact ratio_le_of_bound A hc (h A)

theorem values_bounded (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    BddAbove (values m p) := by
  refine ⟨((1 + Real.sqrt (m : ℝ)) / 2) ^ (1 - 1 / p), ?_⟩
  rintro _ ⟨n,A,rfl⟩
  exact ratio_le_of_bound A (by positivity) (mi20_global_hadamard_bound hm hp hp' A)

theorem ratio_le_sharp (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) (A : Tuple m n) :
    ratio p A ≤ sharp m p :=
  le_csSup (values_bounded hm hp hp') (mem_values _ _)

theorem sharp_nonneg (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) : 0 ≤ sharp m p :=
  (ratio_nonneg _ _).trans (ratio_le_sharp hm hp hp' (0 : Tuple m 1))

theorem sharp_bound (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) (A : Tuple m n) :
    num p A ≤ sharp m p * den p A := by
  rcases (den_nonneg p A).eq_or_lt with h|h
  · have hin : num p A ≤ ((1 + Real.sqrt (m : ℝ)) / 2) ^ (1 - 1 / p) * den p A :=
      mi20_global_hadamard_bound hm hp hp' A
    simpa only [← h, mul_zero] using hin
  · exact (div_le_iff₀ h).mp (ratio_le_sharp hm hp hp' A)

/-- A least constant statement with raw Schatten inequalities as competitors. -/
def admissible (m : ℕ) (p : ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ {n : ℕ} (A : Tuple m n), num p A ≤ c * den p A}

theorem sharp_isLeast (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    IsLeast (admissible m p) (sharp m p) :=
  ⟨⟨sharp_nonneg hm hp hp', fun A => sharp_bound hm hp hp' A⟩,
    fun _ h => sharp_le h.1 h.2⟩

end Lee

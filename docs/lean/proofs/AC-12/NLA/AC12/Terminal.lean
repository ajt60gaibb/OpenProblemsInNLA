import NLA.AC12.RowExpansion
import NLA.AC12.Witness

open Finset

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.AC12

/-- Permanent cofactors obtained by deleting the first row and one column. -/
def cofactors {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Fin (n + 1) → ℤ :=
  fun j => (A.submatrix Fin.succ j.succAbove).permanent

/-- The value set for the free first row is exactly the set of signed sums of
the cofactors. The hypotheses describe only the entries in the fixed suffix. -/
theorem permanent_firstRow_iff {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (tailSigns : ∀ i : Fin n, ∀ j, A i.succ j = -1 ∨ A i.succ j = 1)
    (tailShape : ∀ (i : Fin n) j, j < i.succ → A i.succ j = 1)
    (target : ℤ) :
    (∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
        IsSign B ∧ PositiveBelowDiagonal B ∧
        (∀ (i : Fin n) j, B i.succ j = A i.succ j) ∧ B.permanent = target) ↔
      ∃ signs : Fin (n + 1) → ℤ,
        (∀ j, signs j = -1 ∨ signs j = 1) ∧
        (∑ j, signs j * cofactors A j) = target := by
  constructor
  · rintro ⟨B, sign, _, sameTail, hval⟩
    refine ⟨B 0, sign 0, ?_⟩
    rw [← hval, permanent_expandRowZero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have minor : A.submatrix Fin.succ j.succAbove = B.submatrix Fin.succ j.succAbove := by
      apply Matrix.ext
      intro i k
      exact (sameTail i (j.succAbove k)).symm
    rw [cofactors, minor]
  · rintro ⟨signs, sign, hval⟩
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      fun i => Fin.cases signs (fun k => A k.succ) i
    refine ⟨B, ?_, ?_, fun _ _ => rfl, ?_⟩
    · intro i j
      exact Fin.cases (sign j) (fun k => tailSigns k j) i
    · intro i j hj
      refine Fin.cases (motive := fun k => j < k → B k j = 1) ?_ (fun k => tailShape k j) i hj
      exact fun h => (Fin.not_lt_zero _ h).elim
    · rw [permanent_expandRowZero, ← hval]
      rfl

/-- Exact exclusion in the normalized restricted family is sufficient for the
full negative answer. The excluded value must be proved for every such matrix. -/
theorem refute_of_normalizedExclusion
    (exclude : ∀ B : Matrix (Fin 11) (Fin 11) ℤ,
      IsSign B → PositiveBelowDiagonal B → (∀ j, B (Fin.last 10) j = 1) →
        B.permanent.natAbs ≠ 2029568) :
    ¬ OriginalConjecture := by
  intro universal
  obtain ⟨B, sign, shape, value⟩ := universal 11 (by decide) witness witness_isSign
  obtain ⟨sign', shape', last', absEq⟩ := normalizeLastColumn_properties B sign shape
  apply exclude (normalizeLastColumn B) sign' shape' last'
  rw [absEq, value, witness_permanent]
  rfl

#assert_trust kernel permanent_firstRow_iff
#assert_trust kernel refute_of_normalizedExclusion

end NLA.AC12

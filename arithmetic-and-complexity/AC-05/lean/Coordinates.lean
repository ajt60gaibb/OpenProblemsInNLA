import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace NLA.AC05

abbrev Pair := Fin 2 × Fin 2
abbrev Coefficients (I : Type*) := I → I → I → ℂ

/-- The three mode flattenings, with the selected tensor index as the row. -/
def flattenX {I : Type*} (T : Coefficients I) : Matrix I (I × I) ℂ :=
  fun i jk => T i jk.1 jk.2

def flattenY {I : Type*} (T : Coefficients I) : Matrix I (I × I) ℂ :=
  fun j ki => T ki.2 j ki.1

def flattenZ {I : Type*} (T : Coefficients I) : Matrix I (I × I) ℂ :=
  fun k ij => T ij.1 ij.2 k

def Concise {I : Type*} [Fintype I] (T : Coefficients I) : Prop :=
  (flattenX T).rank = Fintype.card I ∧
  (flattenY T).rank = Fintype.card I ∧
  (flattenZ T).rank = Fintype.card I

def StandardTight {I : Type*} (T : Coefficients I) : Prop :=
  ∃ a b c : I → ℤ, Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
    ∀ i j k, T i j k ≠ 0 → a i + b j + c k = 0

/-- Independent coordinate changes on each leg. Invertible matrices range over
all changes from one basis to another. -/
def coordinateChange {I : Type*} [Fintype I] (U V W : Matrix I I ℂ)
    (T : Coefficients I) : Coefficients I :=
  fun i j k => ∑ a, ∑ b, ∑ c, U i a * V j b * W k c * T a b c

def Tight {I : Type*} [Fintype I] [DecidableEq I] (T : Coefficients I) : Prop :=
  ∃ U V W : Matrix I I ℂ, IsUnit U ∧ IsUnit V ∧ IsUnit W ∧
    StandardTight (coordinateChange U V W T)

private theorem coordinateChange_one {I : Type*} [Fintype I] [DecidableEq I]
    (T : Coefficients I) : coordinateChange 1 1 1 T = T := by
  ext i j k
  simp [coordinateChange, Matrix.one_apply, ite_mul, mul_ite]

/-- The coefficient tensor of two-by-two matrix multiplication in cyclic coordinates. -/
def witness : Coefficients Pair := fun x y z =>
  if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

private theorem rank_eq_card_of_select {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix I J ℂ) (select : I → J)
    (h : ∀ i j, M i (select j) = (1 : Matrix I I ℂ) i j) :
    M.rank = Fintype.card I := by
  let N : Matrix J I ℂ := fun k j => if k = select j then 1 else 0
  have heq : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [N, mul_ite, h]
  apply le_antisymm (Matrix.rank_le_card_height M)
  have hr := Matrix.rank_mul_le_left M N
  rwa [heq, Matrix.rank_one] at hr

theorem witness_concise : Concise witness := by
  refine ⟨rank_eq_card_of_select _ (fun x => ((x.2, 0), (0, x.1))) ?_,
    rank_eq_card_of_select _ (fun y => ((y.2, 0), (0, y.1))) ?_,
    rank_eq_card_of_select _ (fun z => ((z.2, 0), (0, z.1))) ?_⟩
  · intro i j
    simp [flattenX, witness, Matrix.one_apply, Prod.ext_iff, and_comm, eq_comm]
  · intro i j
    simp [flattenY, witness, Matrix.one_apply, Prod.ext_iff, and_comm, eq_comm]
  · intro i j
    simp [flattenZ, witness, Matrix.one_apply, Prod.ext_iff, eq_comm]

private def xLabel (x : Pair) : ℤ := x.1.val + 2 * x.2.val
private def yLabel (y : Pair) : ℤ := -2 * y.1.val + 4 * y.2.val
private def zLabel (z : Pair) : ℤ := -4 * z.1.val - z.2.val

theorem witness_tight : Tight witness := by
  refine ⟨1, 1, 1, isUnit_one, isUnit_one, isUnit_one, ?_⟩
  rw [coordinateChange_one]
  refine ⟨xLabel, yLabel, zLabel, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [xLabel] at h
    exact Prod.ext (Fin.ext (by omega : i.val = i'.val))
      (Fin.ext (by omega : j.val = j'.val))
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [yLabel] at h
    exact Prod.ext (Fin.ext (by omega : i.val = i'.val))
      (Fin.ext (by omega : j.val = j'.val))
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [zLabel] at h
    exact Prod.ext (Fin.ext (by omega : i.val = i'.val))
      (Fin.ext (by omega : j.val = j'.val))
  · rintro ⟨i, j⟩ ⟨j', k⟩ ⟨k', i'⟩ hnz
    have hs : j = j' ∧ k = k' ∧ i' = i := by
      unfold witness at hnz
      split at hnz <;> simp_all
    obtain ⟨rfl, rfl, rfl⟩ := hs
    simp only [xLabel, yLabel, zLabel]
    omega

end NLA.AC05

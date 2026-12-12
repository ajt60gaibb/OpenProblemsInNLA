import Lee.RangeProjection
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Enlarging a projection to a sum of its blockwise ranges costs a factor
of at most the number of blocks. This avoids choosing bases in the ranges.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Neutral
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] {m : ℕ}

private theorem rank_add (A B : Matrix ι ι ℂ) : (A+B).rank ≤ A.rank+B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem summed_rank (A : Fin m → Matrix ι ι ℂ) (s : Finset (Fin m)) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add _ _).trans (Nat.add_le_add_left ih _)

variable [DecidableEq ι]

/-- The range of V is contained in the range of a projection W commuting
with each of the blocks. Its rank is at most m times the rank of V. -/
theorem span_bound
    (E : Fin m → Matrix ι ι ℂ) (he : ∀ i, (E i).IsHermitian)
    (ho : ∀ i j, E i * E j = if i = j then E i else 0) (hs : ∑ i, E i = 1)
    (V : Matrix ι ι ℂ) (hv : V.IsHermitian) (hv2 : V*V=V) :
    ∃ W : Matrix ι ι ℂ, W.IsHermitian ∧ W*W=W ∧ W*V=V ∧ W.rank ≤ m * V.rank ∧
      ∀ i, E i * W = W * E i := by
  let B := ∑ i, E i * V * E i
  have hb : B.PosSemidef := by
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    have h : V.PosSemidef := by
      simpa only [hv.eq,hv2] using Matrix.posSemidef_conjTranspose_mul_self V
    simpa only [(he i).eq] using h.conjTranspose_mul_mul_same (E i)
  have hleft (i : Fin m) : E i * B = E i * V * E i := by
    unfold B
    rw [Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc, ho]
    simp [ite_mul]
  have hright (i : Fin m) : B * E i = E i * V * E i := by
    have h := congrArg Matrix.conjTranspose (hleft i)
    simpa only [conjTranspose_mul, hb.isHermitian.eq, (he i).eq, hv.eq, Matrix.mul_assoc] using h
  obtain ⟨W,hw,hw2,hwb,hr,hcomm⟩ := support B hb
  refine ⟨W,hw,hw2,?_,?_,fun i => hcomm _ ((hleft i).trans (hright i).symm)⟩
  · have hkill (i : Fin m) : V * E i * (1-W) = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul, conjTranspose_mul, (isHermitian_one.sub hw).eq, (he i).eq, hv.eq]
      have hmain : (1-W) * (E i * V * E i) * (1-W) = 0 := by
        rw [← hright, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hwb,
          sub_self, Matrix.zero_mul, Matrix.zero_mul]
      simp only [Matrix.mul_assoc] at hmain ⊢
      rw [← Matrix.mul_assoc V V, hv2]
      exact hmain
    have hall := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => hkill i)
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
      sub_eq_zero] at hall
    simpa only [Matrix.conjTranspose_mul, hw.eq, hv.eq] using congrArg Matrix.conjTranspose hall.symm
  · apply hr.trans
    refine (summed_rank (fun i => E i * V * E i) Finset.univ).trans ?_
    have h : ∀ i, (E i * V * E i).rank ≤ V.rank :=
      fun i => (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

end Lee.Neutral

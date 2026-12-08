import NLA.TR28.Hash
import NLA.TR28.RankTransfer

/-! The finite-field hash sees at least the rational rank of the full
difference vectors for sufficiently large primes. Tightness determines the
last row from the first rows, so the omission of the last row from the hash
constraints loses no rational rank. -/

open Matrix
open scoped Matrix

namespace NLA.TR28

private theorem rank_drop_last {K : Type*} [Field K] {L N : ℕ}
    (M : Matrix (Fin (L + 1)) (Fin N) K) (hM : ∀ j, ∑ i, M i j = 0) :
    (M.submatrix Fin.castSucc id).rank = M.rank := by
  let B : Matrix (Fin L) (Fin N) K := M.submatrix Fin.castSucc id
  let E : Matrix (Fin (L + 1)) (Fin L) K :=
    fun i j => Fin.lastCases (-1) (fun a => if a = j then 1 else 0) i
  have hfactor : E * B = M := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · have hj := hM j
      rw [Fin.sum_univ_castSucc] at hj
      rw [Matrix.mul_apply]
      simpa [E, B, Finset.sum_neg_distrib] using (eq_neg_of_add_eq_zero_right hj).symm
    · rw [Matrix.mul_apply]
      simp [E, B]
  apply le_antisymm (Matrix.rank_submatrix_le _ _ _)
  calc
    M.rank = (E * B).rank := congrArg Matrix.rank hfactor.symm
    _ ≤ B.rank := Matrix.rank_mul_le_right E B

private theorem differenceMap_rank {K : Type} [Field K] {L N : ℕ}
    (A C : Matrix (Fin (L + 1)) (Fin N) K) :
    Module.finrank K (LinearMap.range (differenceMap A C)) =
      ((C - A).submatrix Fin.castSucc id).rank := rfl

/-- The rational collision span is the column span of the integer difference
matrix after extending scalars. -/
theorem differenceSpan_finrank_eq_rank {k N : ℕ} {S : Finset (Fin k → ℚ)}
    (I J : Fin N → S) (A C : Matrix (Fin k) (Fin N) ℤ)
    (hA : ∀ i t, (A i t : ℚ) = (I t).1 i)
    (hC : ∀ i t, (C i t : ℚ) = (J t).1 i) :
    Module.finrank ℚ (_root_.TR28.differenceSpan I J) =
      ((C - A).map (Int.castRingHom ℚ)).rank := by
  have hcols : (fun t => (J t).val - (I t).val) =
      ((C - A).map (Int.castRingHom ℚ)).col := by
    funext t i
    change (J t).val i - (I t).val i = ((C i t - A i t : ℤ) : ℚ)
    rw [Int.cast_sub, hA, hC]
  rw [Matrix.rank_eq_finrank_span_cols, _root_.TR28.differenceSpan, hcols]

/-- One prime cutoff suffices for all tight edges over a fixed integer alphabet.
The hash constraints use the first L rows of the difference matrix. Their
rank over the finite field is at least the full rational rank. -/
theorem exists_hash_rank_cutoff {L : ℕ} (letters : Finset (Fin (L + 1) → ℤ)) :
    ∃ P : ℕ, ∀ N p : ℕ, ∀ [Fact p.Prime], P < p →
      ∀ A C : Matrix (Fin (L + 1)) (Fin N) ℤ,
        (∀ t, A.col t ∈ letters) → (∀ t, C.col t ∈ letters) →
        (∀ t, ∑ i, A i t = 0) → (∀ t, ∑ i, C i t = 0) →
        ((C - A).map (Int.castRingHom ℚ)).rank ≤
          Module.finrank (ZMod p) (LinearMap.range
            (differenceMap (A.map (Int.castRingHom (ZMod p)))
              (C.map (Int.castRingHom (ZMod p))))) := by
  classical
  let S : Finset (Fin L → ℤ) :=
    (letters.product letters).image fun z i => z.2 i.castSucc - z.1 i.castSucc
  obtain ⟨P, hP⟩ := exists_prime_rank_cutoff S
  refine ⟨P, ?_⟩
  intro N p _ hp A C hA hC hAt hCt
  let M : Matrix (Fin (L + 1)) (Fin N) ℤ := C - A
  have hshort (t : Fin N) : (M.submatrix Fin.castSucc id).col t ∈ S := by
    exact Finset.mem_image.mpr
      ⟨(A.col t, C.col t), Finset.mem_product.mpr ⟨hA t, hC t⟩, rfl⟩
  let Q := M.map (Int.castRingHom ℚ)
  have hQ (t : Fin N) : ∑ i, Q i t = 0 := by
    change ∑ i, Int.castRingHom ℚ (C i t - A i t) = 0
    rw [← map_sum, Finset.sum_sub_distrib, hAt, hCt, sub_self, map_zero]
  have hQrank := rank_drop_last Q hQ
  have hmod := hP (Fin N) p (Fact.out : p.Prime) hp _ hshort
  rw [← hQrank, differenceMap_rank]
  have hcast :
      (C.map (Int.castRingHom (ZMod p)) - A.map (Int.castRingHom (ZMod p))).submatrix
          Fin.castSucc id =
        (M.submatrix Fin.castSucc id).map (Int.castRingHom (ZMod p)) := by
    ext i j
    exact (map_sub (Int.castRingHom (ZMod p)) _ _).symm
  rw [hcast]
  exact hmod

end NLA.TR28

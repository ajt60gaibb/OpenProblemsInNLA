import Mathlib

/-!
# Uniform rank preservation from below for bounded integer columns

A rational column basis drawn from a prescribed finite set has a nonzero integer
Gram determinant. Avoiding primes up to the largest absolute Gram determinant
over subsets of that finite set makes the cutoff independent of the number of
columns of the input matrix.
-/

open Matrix
open scoped Matrix

universe u v

namespace NLA.TR28

private def columns {ι : Type u} (T : Finset (ι → ℤ)) : Matrix ι T ℤ :=
  fun i j => j.1 i

private noncomputable def gramDet {ι : Type u} [Fintype ι]
    (T : Finset (ι → ℤ)) : ℤ :=
  let _ : DecidableEq ↥T := Classical.decEq _
  ((columns T)ᵀ * columns T).det

private theorem cast_det_gram {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {R : Type*} [CommRing R] (B : Matrix ι κ ℤ) :
    ((((Bᵀ * B).det : ℤ) : R)) =
      ((B.map (Int.castRingHom R))ᵀ * B.map (Int.castRingHom R)).det := by
  change Int.castRingHom R ((Bᵀ * B).det) = _
  rw [RingHom.map_det]
  congr 1
  exact Matrix.map_mul

private theorem gramDet_cast {ι : Type u} [Fintype ι] {R : Type*} [CommRing R]
    (T : Finset (ι → ℤ)) :
    let B := (columns T).map (Int.castRingHom R)
    let _ : DecidableEq ↥T := Classical.decEq _
    (gramDet T : R) = (Bᵀ * B).det := by
  let _ : DecidableEq ↥T := Classical.decEq _
  exact cast_det_gram (columns T)

private theorem gram_det_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℚ) (hB : LinearIndependent ℚ B.col) : (Bᵀ * B).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hxker : x ∈ LinearMap.ker (Bᵀ * B).mulVecLin := hzero
  rw [Matrix.ker_mulVecLin_transpose_mul_self] at hxker
  have hBzero : B *ᵥ x = 0 := hxker
  exact hx ((Matrix.mulVec_injective_iff.mpr hB) (hBzero.trans (by simp)))

private theorem gramDet_ne_zero {ι : Type u} [Fintype ι] (T : Finset (ι → ℤ))
    (h : LinearIndependent ℚ ((columns T).map (Int.castRingHom ℚ)).col) : gramDet T ≠ 0 := by
  intro hzero
  let _ : DecidableEq ↥T := Classical.decEq _
  have hcast := gramDet_cast (R := ℚ) T
  rw [hzero, Int.cast_zero] at hcast
  exact gram_det_ne_zero _ h hcast.symm

/-- One cutoff works for all finite matrices whose integer columns belong to a
given finite set. Above the cutoff, reduction modulo a prime preserves at least
the full rational rank. -/
theorem exists_prime_rank_cutoff {ι : Type u} [Fintype ι] (S : Finset (ι → ℤ)) :
    ∃ P : ℕ, ∀ (κ : Type v) [Fintype κ] (p : ℕ),
      p.Prime → P < p → ∀ A : Matrix ι κ ℤ,
        (∀ j, A.col j ∈ S) →
        (A.map (Int.castRingHom ℚ)).rank ≤
          (A.map (Int.castRingHom (ZMod p))).rank := by
  classical
  let P : ℕ := S.powerset.sup fun T => (gramDet T).natAbs
  refine ⟨P, ?_⟩
  intro κ _ p hp hP A hA
  let _ : Fact p.Prime := ⟨hp⟩
  let C := A.map (Int.castRingHom ℚ)
  obtain ⟨basis, hbasis, hbasis_span, hbasis_indep⟩ :=
    exists_linearIndependent ℚ (Set.range C.col)
  let T := (Finset.univ.image A.col).filter fun z => (fun i => (z i : ℚ)) ∈ basis
  have hsub : T ⊆ S := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
    exact hA j
  let B := (columns T).map (Int.castRingHom ℚ)
  have hB_range : Set.range B.col = basis := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact (Finset.mem_filter.mp j.2).2
    · intro hz
      obtain ⟨j, rfl⟩ := hbasis hz
      refine ⟨⟨A.col j, Finset.mem_filter.mpr ⟨?_, hz⟩⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  let f : ↥T → basis := fun j => ⟨B.col j, hB_range ▸ Set.mem_range_self j⟩
  have hf : Function.Injective f := by
    intro j k h
    apply Subtype.ext
    funext i
    have hi : (j.1 i : ℚ) = (k.1 i : ℚ) :=
      congrFun (congrArg Subtype.val h) i
    exact Int.cast_injective hi
  have hB_indep : LinearIndependent ℚ B.col := hbasis_indep.comp f hf
  have hC_rank : C.rank = Fintype.card ↥T := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hbasis_span, ← hB_range]
    exact finrank_span_eq_card hB_indep
  have hdet : gramDet T ≠ 0 := gramDet_ne_zero T hB_indep
  have hbound : (gramDet T).natAbs ≤ P :=
    Finset.le_sup (f := fun T => (gramDet T).natAbs) (Finset.mem_powerset.mpr hsub)
  have hdet_mod : (gramDet T : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (gramDet T) p).mp h
    have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hdet
    have hp_le : p ≤ (gramDet T).natAbs := by simpa only [Int.natAbs_natCast] using hle
    exact (not_le_of_gt hP) (hp_le.trans hbound)
  let _ : DecidableEq ↥T := Classical.decEq _
  let D := (columns T).map (Int.castRingHom (ZMod p))
  have hD_det : (Dᵀ * D).det ≠ 0 :=
    (gramDet_cast (R := ZMod p) T) ▸ hdet_mod
  have hcol (j : ↥T) : ∃ k, A.col k = j.1 := by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp j.2).1
    exact ⟨k, hk⟩
  choose s hs using hcol
  have hD_sub : D = (A.map (Int.castRingHom (ZMod p))).submatrix id s := by
    ext i j
    change (j.1 i : ZMod p) = (A.col (s j) i : ZMod p)
    rw [hs]
  calc
    C.rank = Fintype.card ↥T := hC_rank
    _ = (Dᵀ * D).rank := (Matrix.rank_of_det_ne_zero hD_det).symm
    _ ≤ D.rank := Matrix.rank_mul_le_right _ _
    _ ≤ (A.map (Int.castRingHom (ZMod p))).rank := by
      rw [hD_sub]
      exact Matrix.rank_submatrix_le _ _ _

end NLA.TR28

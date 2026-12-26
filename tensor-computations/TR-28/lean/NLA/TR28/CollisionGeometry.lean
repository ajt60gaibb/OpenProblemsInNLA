import NLA.TR28.Edges
import NLA.TR28.DickeEntropy
import NLA.TR28.HashRank

/-! Literal rational spans of actual Dicke edge differences and their finite-field detection. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- The span of the actual rational differences of the two columns at every position. -/
def collisionSpan {n N : ℕ} {d : Fin n → ℕ} (I J : Columns d N) :
    Submodule ℚ (Fin (modeCount d) → ℚ) :=
  Submodule.span ℚ (Set.range fun t => tightVector (J t) - tightVector (I t))

private theorem tightVector_injective {n : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d) :
    Function.Injective (tightVector (d := d)) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact tightLabel_injective hk (Int.cast_injective (congrFun h i))

/-- A collision between distinct edges has positive-dimensional difference span. -/
theorem collisionSpan_ne_bot {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    {I J : Columns d N} (h : I ≠ J) : collisionSpan I J ≠ ⊥ := by
  intro hb
  apply h
  funext t
  have hm : tightVector (J t) - tightVector (I t) ∈ collisionSpan I J :=
    Submodule.subset_span (Set.mem_range_self t)
  rw [hb, Submodule.mem_bot] at hm
  exact (tightVector_injective hk (sub_eq_zero.mp hm)).symm

/-- The span is in the appropriate fixed-mode zero-sum subspace. -/
theorem collisionSpan_fixed {n N : ℕ} {d : Fin n → ℕ} {I J : Columns d N}
    {i : Fin (modeCount d)} (hi : wordEdge I i = wordEdge J i) :
    FixedModeDifference i (collisionSpan I J) := by
  unfold FixedModeDifference
  intro v hv
  refine Submodule.span_induction (p := fun w _ => w i = 0 ∧ (∑ a, w a) = 0) ?_ ?_ ?_ ?_ hv
  · rintro w ⟨t, rfl⟩
    have he : (I t).val i = (J t).val i := congrFun hi t
    have hs (x : DickeSupport d) : (∑ a, tightVector x a) = 0 := by
      simp only [tightVector]
      exact_mod_cast sum_tightLabel_zero x
    constructor
    · change (tightLabel d ((J t).val i) : ℚ) - (tightLabel d ((I t).val i) : ℚ) = 0
      rw [he, sub_self]
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hs, sub_self]
  · simp
  · intro x y _ _ hx hy
    simp [hx.1, hy.1, Finset.sum_add_distrib, hx.2, hy.2]
  · intro c x _ hx
    simp [hx.1, ← Finset.mul_sum, hx.2]

private def differenceAlphabet {n : ℕ} (d : Fin n → ℕ) :
    Finset (Fin (modeCount d) → ℚ) := by
  classical
  exact (Finset.univ : Finset (DickeSupport d × DickeSupport d)).image
    (fun p => tightVector p.2 - tightVector p.1)

/-- The finite list includes every nonzero span of differences of edges sharing a mode. -/
def possibleCollisionSpans {n : ℕ} (d : Fin n → ℕ) :
    Finset (Submodule ℚ (Fin (modeCount d) → ℚ)) := by
  classical
  exact ((differenceAlphabet d).powerset.image
    (fun S : Finset (Fin (modeCount d) → ℚ) => Submodule.span ℚ (S : Set (Fin (modeCount d) → ℚ)))).filter
    (fun V => V ≠ ⊥ ∧ ∃ j, FixedModeDifference j V)

set_option maxHeartbeats 500000 in
theorem collisionSpan_mem {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    {I J : Columns d N} (hne : I ≠ J) (hshare : ShareMode I J) :
    collisionSpan I J ∈ possibleCollisionSpans d := by
  classical
  have hset (t : Fin N) : tightVector (J t) - tightVector (I t) ∈ differenceAlphabet d :=
    Finset.mem_image.mpr ⟨(I t, J t), Finset.mem_univ _, rfl⟩
  let S := Finset.univ.image (fun t => tightVector (J t) - tightVector (I t))
  have hS : S ⊆ differenceAlphabet d := by
    intro w hw
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
    exact hset t
  have hspan : Submodule.span ℚ (S : Set (Fin (modeCount d) → ℚ)) = collisionSpan I J := by
    unfold collisionSpan
    congr 1
    ext w
    simp [S]
  obtain ⟨i, hi⟩ := hshare
  have hm : collisionSpan I J ∈ (differenceAlphabet d).powerset.image
      (fun A : Finset (Fin (modeCount d) → ℚ) => Submodule.span ℚ (A : Set _)) :=
    Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, hspan⟩
  exact Finset.mem_filter.mpr ⟨hm, collisionSpan_ne_bot hk hne, i, collisionSpan_fixed hi⟩

theorem mem_possibleCollisionSpans {n : ℕ} {d : Fin n → ℕ}
    {V : Submodule ℚ (Fin (modeCount d) → ℚ)} (hV : V ∈ possibleCollisionSpans d) :
    V ≠ ⊥ ∧ ∃ j, FixedModeDifference j V := by
  classical
  exact (Finset.mem_filter.mp hV).2

private def hashAlphabet {n : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d) :
    Finset (Fin ((modeCount d - 1) + 1) → ℤ) := by
  classical
  exact (Finset.univ : Finset (DickeSupport d)).image
    (fun x i => tightLabel d (x.val (hashModes hk i)))

private theorem rationalRank_eq_span {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (I J : Columns d N) :
    ((edgeMatrix hk J - edgeMatrix hk I).map (Int.castRingHom ℚ)).rank =
      Module.finrank ℚ (collisionSpan I J) := by
  let M : Matrix (Fin (modeCount d)) (Fin N) ℚ :=
    fun i t => tightVector (J t) i - tightVector (I t) i
  have he : (edgeMatrix hk J - edgeMatrix hk I).map (Int.castRingHom ℚ) =
      M.submatrix (hashModes hk) id := by
    apply Matrix.ext
    intro i t
    change (Int.castRingHom ℚ) (tightLabel d ((J t).val (hashModes hk i)) -
      tightLabel d ((I t).val (hashModes hk i))) = _
    rw [map_sub]
    rfl
  rw [he]
  calc
    _ = M.rank := Matrix.rank_submatrix M (hashModes hk) (Equiv.refl (Fin N))
    _ = _ := by rw [Matrix.rank_eq_finrank_span_cols]; rfl

/-- One modulus cutoff preserves all the rational ranks needed for finite field hashing. -/
theorem exists_dicke_hash_cutoff {n : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d) :
    ∃ P : ℕ, ∀ N p : ℕ, ∀ [Fact p.Prime], P < p → ∀ I J : Columns d N,
      Module.finrank ℚ (collisionSpan I J) ≤
        Module.finrank (ZMod p) (LinearMap.range (differenceMap
          ((edgeMatrix hk I).map (Int.castRingHom (ZMod p)))
          ((edgeMatrix hk J).map (Int.castRingHom (ZMod p))))) := by
  classical
  obtain ⟨P, hP⟩ := exists_hash_rank_cutoff (hashAlphabet hk)
  refine ⟨P, ?_⟩
  intro N p _ hp I J
  have hmem (X : Columns d N) (t : Fin N) : (edgeMatrix hk X).col t ∈ hashAlphabet hk :=
    Finset.mem_image.mpr ⟨X t, Finset.mem_univ _, rfl⟩
  have h := hP N p hp (edgeMatrix hk I) (edgeMatrix hk J) (hmem I) (hmem J)
    (edgeMatrix_tight hk I) (edgeMatrix_tight hk J)
  rwa [rationalRank_eq_span] at h

end NLA.TR28

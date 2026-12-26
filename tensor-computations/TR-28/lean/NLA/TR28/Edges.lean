import NLA.TR28.Coordinate
import NLA.TR28.DickeSupport
import NLA.TR28.BalancedType
import NLA.TR28.Hash

/-! Identify global support and its counting subset before applying hash filters. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- An actual edge is a list of full Dicke support columns. -/
abbrev Columns {n : ℕ} (d : Fin n → ℕ) (N : ℕ) := Fin N → DickeSupport d

/-- Transpose the list of columns to the independent grouped mode words. -/
def wordEdge {n N : ℕ} {d : Fin n → ℕ} (I : Columns d N) :
    TensorIndex (modeCount d) (Word n N) :=
  fun i t => (I t).val i

theorem wordEdge_injective {n N : ℕ} {d : Fin n → ℕ} :
    Function.Injective (wordEdge (d := d) (N := N)) := by
  intro I J h
  funext t
  apply Subtype.ext
  funext i
  exact congrFun (congrFun h i) t

/-- The full support of the grouped tensor power as a finite set of actual edges. -/
def fullSupport {n : ℕ} (d : Fin n → ℕ) (N : ℕ) :
    Finset (TensorIndex (modeCount d) (Word n N)) := by
  classical
  exact Finset.univ.image wordEdge

theorem mem_fullSupport {n N : ℕ} {d : Fin n → ℕ}
    {x : TensorIndex (modeCount d) (Word n N)} :
    x ∈ fullSupport d N ↔ dickePower d N x = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h
    unfold dickePower wordEdge
    exact Finset.prod_eq_one (fun t _ => (I t).property)
  · intro hx
    have hcol (t : Fin N) : dicke d (fun i => x i t) = 1 := by
      unfold dicke
      split_ifs with h
      · rfl
      · exfalso
        have hz : dicke d (fun i => x i t) = 0 := if_neg h
        have hprod : dickePower d N x = 0 := Finset.prod_eq_zero (Finset.mem_univ t) hz
        exact zero_ne_one (hprod.symm.trans hx)
    exact Finset.mem_image.mpr ⟨fun t => ⟨fun i => x i t, hcol t⟩, Finset.mem_univ _, rfl⟩

/-- The candidates are a counting subset of the whole support. -/
def candidateEdges {n : ℕ} (d : Fin n → ℕ) (t : ℕ) :
    Finset (TensorIndex (modeCount d) (Word n (Fintype.card (DickeSupport d) * t))) := by
  classical
  exact (balancedSet (DickeSupport d) t).image wordEdge

theorem candidateEdges_subset {n : ℕ} (d : Fin n → ℕ) (t : ℕ) :
    candidateEdges d t ⊆ fullSupport d (Fintype.card (DickeSupport d) * t) :=
  Finset.image_subset_image (Finset.subset_univ _)

/-- Sharing one grouped coordinate means agreement at that original mode in every column. -/
def ShareMode {n N : ℕ} {d : Fin n → ℕ} (I J : Columns d N) : Prop :=
  ∃ i, wordEdge I i = wordEdge J i

/-- All potential colliders prior to choosing a hash, with the first edge in the counting class. -/
def potentialPairs {n : ℕ} (d : Fin n → ℕ) (t : ℕ) :
    Finset (Columns d (Fintype.card (DickeSupport d) * t) ×
      Columns d (Fintype.card (DickeSupport d) * t)) := by
  classical
  exact ((balancedSet (DickeSupport d) t).product Finset.univ).filter
    (fun p => p.1 ≠ p.2 ∧ ShareMode p.1 p.2)

theorem mem_potentialPairs {n t : ℕ} {d : Fin n → ℕ}
    {p : Columns d (Fintype.card (DickeSupport d) * t) × Columns d (Fintype.card (DickeSupport d) * t)} :
    p ∈ potentialPairs d t ↔ p.1 ∈ balancedSet (DickeSupport d) t ∧ p.1 ≠ p.2 ∧ ShareMode p.1 p.2 := by
  classical
  simp [potentialPairs]

/-- Use the same mode order for the hash's distinguished last mode. -/
def hashModes {n : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d) :
    Fin ((modeCount d - 1) + 1) ≃ Fin (modeCount d) :=
  finCongr (Nat.sub_add_cancel (by omega))

/-- The tight-label matrix of an actual edge in the hash mode convention. -/
def edgeMatrix {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d) (I : Columns d N) :
    Matrix (Fin ((modeCount d - 1) + 1)) (Fin N) ℤ :=
  fun i t => tightLabel d (wordEdge I (hashModes hk i) t)

theorem edgeMatrix_tight {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (I : Columns d N) (t : Fin N) : (∑ i, edgeMatrix hk I i t) = 0 := by
  change (∑ i, tightLabel d ((I t).val (hashModes hk i))) = 0
  rw [(hashModes hk).sum_comp (fun i => tightLabel d ((I t).val i))]
  exact sum_tightLabel_zero (I t)

theorem edgeMatrix_cast_tight {K : Type} [Field K] {n N : ℕ} {d : Fin n → ℕ}
    (hk : 0 < modeCount d) (I : Columns d N) :
    Tight ((edgeMatrix hk I).map (Int.castRingHom K)) := by
  intro t
  change (∑ i, (Int.castRingHom K) (edgeMatrix hk I i t)) = 0
  rw [← map_sum, edgeMatrix_tight, map_zero]

theorem shareMode_cast {K : Type} [Field K] {n N : ℕ} {d : Fin n → ℕ}
    (hk : 0 < modeCount d) {I J : Columns d N} (h : ShareMode I J) :
    ∃ i, ((edgeMatrix hk I).map (Int.castRingHom K)) i =
      ((edgeMatrix hk J).map (Int.castRingHom K)) i := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, rfl⟩ := (hashModes hk).surjective i
  refine ⟨j, ?_⟩
  change (fun t => (tightLabel d (wordEdge I (hashModes hk j) t) : K)) =
    fun t => (tightLabel d (wordEdge J (hashModes hk j) t) : K)
  rw [hi]

end NLA.TR28

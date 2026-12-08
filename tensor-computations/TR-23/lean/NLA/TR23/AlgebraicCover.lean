import NLA.TR23.Target
import TR23.GeometryRank

namespace NLA.TR23

open scoped BigOperators ComplexOrder

noncomputable section

abbrev G3 := _root_.TR23.Geometry.Tensor3
abbrev G4 := _root_.TR23.Geometry.Tensor4
abbrev MinorRow := _root_.TR23.Geometry.MinorRow
open _root_.TR23.Geometry (P L appendedMinor cofactor dFlatten flatCoord)

abbrev Poly := MvPolynomial Coordinate ℂ

def flatIndex (p : Fin 27 × Fin 2) : Coordinate :=
  let v := _root_.TR23.Geometry.decode p.1
  (v.1, v.2.1, v.2.2, p.2)

def intoWitness (T : G4 ℂ) : Tensor :=
  fun x => T (_root_.TR23.Geometry.encode x.1 x.2.1 x.2.2.1, x.2.2.2)

def slice {R : Type*} (T : Coordinate → R) (d : Fin 2) : G3 R :=
  fun p => T (flatIndex (p,d))

def xWitness : Tensor := intoWitness (_root_.TR23.Geometry.x ℂ)
def yWitness : Tensor := intoWitness (_root_.TR23.Geometry.y ℂ)

@[simp] theorem slice_xWitness_zero : slice xWitness 0 = P ℂ := by
  funext p
  have he : _root_.TR23.Geometry.encode (_root_.TR23.Geometry.decode p).1
      (_root_.TR23.Geometry.decode p).2.1 (_root_.TR23.Geometry.decode p).2.2 = p := by
    unfold _root_.TR23.Geometry.encode _root_.TR23.Geometry.decode
    simp
  simp [slice, xWitness, intoWitness, flatIndex, _root_.TR23.Geometry.x, he]

def augmented {R : Type*} [CommRing R] (T : G3 R) : Matrix (Option MinorRow) (Fin 27) R :=
  fun r p => r.elim (if p = 5 then 1 else 0) (fun w => L T w p)

def gram {R : Type*} [CommRing R] (T : G3 R) : Matrix (Fin 27) (Fin 27) R :=
  (augmented T).transpose * augmented T

private theorem map_L {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (T : G3 R) :
    (L T).map f = L (fun p => f (T p)) := by
  ext i j
  simp only [Matrix.map_apply, L, map_sum, map_mul, cofactor, map_pow, map_neg, map_one]
  apply Finset.sum_congr rfl
  intro p _
  split
  · simp only [map_one, mul_one]
    congr 1
    exact f.map_det _
  · simp

private theorem map_augmented {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (T : G3 R) :
    (augmented T).map f = augmented (fun p => f (T p)) := by
  ext r p
  cases r with
  | none => simp [augmented, apply_ite f]
  | some r => exact congrFun (congrFun (map_L f T) r) p

def witnessPoly : Poly :=
  (MvPolynomial.X (flatIndex (5,0))) * (gram (slice MvPolynomial.X 0)).det

theorem eval_witnessPoly (T : Tensor) :
    MvPolynomial.eval T witnessPoly = slice T 0 5 * (gram (slice T 0)).det := by
  let f : Poly →+* ℂ := MvPolynomial.eval T
  change f (_ * _) = _
  rw [map_mul, f.map_det]
  have he : (gram (slice MvPolynomial.X 0)).map f = gram (slice T 0) := by
    have hf : (fun p => f (slice MvPolynomial.X 0 p)) = slice T 0 := by
      funext p
      simp [f, slice]
    rw [gram, Matrix.map_mul, Matrix.transpose_map, map_augmented, hf]
    rfl
  change f (MvPolynomial.X _) * ((gram (slice MvPolynomial.X 0)).map f).det = _
  rw [he]
  simp only [f, slice, MvPolynomial.eval_X]

private theorem P_five : P ℂ 5 = 1 := by rfl

private theorem augmented_mulVec_zero_P (v : Fin 27 → ℂ)
    (h : (augmented (P ℂ)).mulVec v = 0) : v = 0 := by
  have hp : (L (P ℂ)).mulVec v = 0 := by
    funext r
    exact congrFun h (some r)
  obtain ⟨c, hc⟩ := (_root_.TR23.Geometry.P_kernel v).mp hp
  have hv : v 5 = 0 := by
    simpa [augmented, Matrix.mulVec, dotProduct] using congrFun h none
  rw [hc] at hv ⊢
  simp [P_five] at hv
  simp [hv]

private theorem gram_det_P : (gram (P ℂ)).det ≠ 0 := by
  have hfixed : (fun p => (starRingEnd ℂ) (P ℂ p)) = P ℂ := by
    funext p
    dsimp [P]
    split <;> simp
  have hs : (augmented (P ℂ)).map star = augmented (P ℂ) := by
    rw [show (augmented (P ℂ)).map star = (augmented (P ℂ)).map (starRingEnd ℂ) from rfl,
      map_augmented, hfixed]
  have ht : (augmented (P ℂ)).conjTranspose = (augmented (P ℂ)).transpose := by
    rw [Matrix.conjTranspose, Matrix.transpose_map, hs]
  intro h
  obtain ⟨v, hv, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  change ((augmented (P ℂ)).transpose * augmented (P ℂ)).mulVec v = 0 at hm
  rw [← ht, Matrix.conjTranspose_mul_self_mulVec_eq_zero] at hm
  exact hv (augmented_mulVec_zero_P v hm)

theorem xWitness_outside (T : Tensor) (hT : T = xWitness) : MvPolynomial.eval T witnessPoly ≠ 0 := by
  rw [hT, eval_witnessPoly, slice_xWitness_zero, P_five, one_mul]
  exact gram_det_P

def minorPoly (i j : Fin 27) : Poly :=
  MvPolynomial.X (flatIndex (i,0)) * MvPolynomial.X (flatIndex (j,1)) -
  MvPolynomial.X (flatIndex (i,1)) * MvPolynomial.X (flatIndex (j,0))

def rankOneFourth : Set Tensor :=
  {T | ∀ i j : Fin 27, MvPolynomial.eval T (minorPoly i j) = 0}

theorem rankOneFourth_closed : ZariskiClosed rankOneFourth := by
  refine ⟨Set.range (fun p : Fin 27 × Fin 27 => minorPoly p.1 p.2), ?_⟩
  ext T
  constructor
  · intro h _ hp
    obtain ⟨ij,rfl⟩ := hp
    exact h ij.1 ij.2
  · intro h i j
    exact h (minorPoly i j) (Set.mem_range_self (i,j))

def minorVanishing (T : Tensor) : Prop :=
  ∀ r : MinorRow, (appendedMinor (slice T 0) (slice T 1) r).det = 0

/-- A nonvanishing pivot polynomial and the appended minor constraints force proportional slices. -/
theorem rankOne_of_minorVanishing {T : Tensor} (hT : minorVanishing T)
    (hopen : MvPolynomial.eval T witnessPoly ≠ 0) : T ∈ rankOneFourth := by
  let x := slice T 0
  let y := slice T 1
  rw [eval_witnessPoly] at hopen
  have hx : x 5 ≠ 0 := fun h => hopen (by rw [show slice T 0 5 = x 5 from rfl, h, zero_mul])
  have hg : (gram x).det ≠ 0 := fun h => hopen (by rw [show gram (slice T 0) = gram x from rfl, h, mul_zero])
  have hK : (L x).mulVec y = 0 := by
    funext r
    change (L x).mulVec y r = 0
    rw [_root_.TR23.Geometry.appended_minor_identity]
    exact hT r
  let c := y 5 / x 5
  let v := y - c • x
  have hv0 : v 5 = 0 := by
    change y 5 - c * x 5 = 0
    rw [div_mul_cancel₀ _ hx, sub_self]
  have hvL : (L x).mulVec v = 0 := by
    simp [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hK, _root_.TR23.Geometry.self_kernel]
  have haug : (augmented x).mulVec v = 0 := by
    funext r
    cases r with
    | none => simp [augmented, Matrix.mulVec, dotProduct, hv0]
    | some r => exact congrFun hvL r
  have hgram : (gram x).mulVec v = 0 := by
    rw [gram, ← Matrix.mulVec_mulVec, haug, Matrix.mulVec_zero]
  have hv : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hg hgram
  have hy : y = c • x := sub_eq_zero.mp hv
  intro i j
  simp only [minorPoly, map_sub, map_mul, MvPolynomial.eval_X]
  change x i * y j - y i * x j = 0
  rw [hy]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem yWitness_not_rankOne : yWitness ∉ rankOneFourth := by
  intro h
  have he := h 0 13
  simp only [minorPoly, map_sub, map_mul, MvPolynomial.eval_X] at he
  change ((1 : ℂ) + 0) * (0 + 1) - (0 + 0) * (0 + 0) = 0 at he
  norm_num at he

theorem closed_cover_from_witnesses (hminor : ∀ T ∈ sublevel cutoff, minorVanishing T)
    (hx : xWitness ∈ sublevel cutoff) (hy : yWitness ∈ sublevel cutoff) :
    ∃ X W : Set Tensor, ZariskiClosed X ∧ ZariskiClosed W ∧
      (sublevel cutoff ∩ X) ⊂ sublevel cutoff ∧
      (sublevel cutoff ∩ W) ⊂ sublevel cutoff ∧
      sublevel cutoff = (sublevel cutoff ∩ X) ∪ (sublevel cutoff ∩ W) := by
  let W : Set Tensor := {T | MvPolynomial.eval T witnessPoly = 0}
  refine ⟨rankOneFourth, W, rankOneFourth_closed, ⟨{witnessPoly}, ?_⟩, ?_, ?_, ?_⟩
  · ext T
    simp [W]
  · exact ssubset_iff_subset_not_subset.mpr ⟨Set.inter_subset_left, fun h => yWitness_not_rankOne (h hy).2⟩
  · exact ssubset_iff_subset_not_subset.mpr ⟨Set.inter_subset_left, fun h => xWitness_outside _ rfl (h hx).2⟩
  · ext T
    constructor
    · intro hT
      by_cases he : MvPolynomial.eval T witnessPoly = 0
      · exact Or.inr ⟨hT, he⟩
      · exact Or.inl ⟨hT, rankOne_of_minorVanishing (hminor T hT) he⟩
    · exact fun h => h.elim And.left And.left

end

end NLA.TR23

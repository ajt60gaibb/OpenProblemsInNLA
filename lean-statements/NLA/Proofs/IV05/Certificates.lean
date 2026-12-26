import Mathlib
import NLA.Statements.IV05

open Matrix Set
open scoped BigOperators

namespace IV05

def Feasible {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ (X *ᵥ y) i) ∧ ∀ i, 0 ≤ (Y *ᵥ (y + b)) i

/-- The objective of the supporting LP forces complementarity at any optimum. -/
theorem optimal_complementarity {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (b y : Fin n → ℝ) (hX : ∀ i j, i ≠ j → X i j ≤ 0)
    (hY : ∀ i j, i ≠ j → Y i j ≤ 0)
    (hy : Feasible X Y b y)
    (hopt : ∀ z, Feasible X Y b z → (∑ i, y i) ≤ ∑ i, z i) :
    ∀ k, (X *ᵥ y) k * (Y *ᵥ (y + b)) k = 0 := by
  classical
  intro k
  by_contra hn
  have hx : 0 < (X *ᵥ y) k :=
    lt_of_le_of_ne (hy.1 k) (fun h => hn (by rw [← h, zero_mul]))
  have hu : 0 < (Y *ᵥ (y + b)) k :=
    lt_of_le_of_ne (hy.2 k) (fun h => hn (by rw [← h, mul_zero]))
  let δ := min ((X *ᵥ y) k / (|X k k| + 1)) ((Y *ᵥ (y + b)) k / (|Y k k| + 1))
  have hδ : 0 < δ := lt_min (div_pos hx (by positivity)) (div_pos hu (by positivity))
  have hδX : δ * (|X k k| + 1) ≤ (X *ᵥ y) k :=
    (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hδY : δ * (|Y k k| + 1) ≤ (Y *ᵥ (y + b)) k :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  let shift : Fin n → ℝ := Pi.single k δ
  let z := y - shift
  have hz : Feasible X Y b z := by
    have vchange (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
        (M *ᵥ (x - shift)) i = (M *ᵥ x) i - M i k * δ := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      simp [shift, Matrix.mulVec_single]
    constructor
    · intro i
      change 0 ≤ (X *ᵥ (y - shift)) i
      rw [vchange]
      by_cases hi : i = k
      · subst i
        have hk := mul_le_mul_of_nonneg_left (le_abs_self (X k k)) hδ.le
        nlinarith [hδX]
      · linarith [hy.1 i, mul_nonpos_of_nonpos_of_nonneg (hX i k hi) hδ.le]
    · intro i
      change 0 ≤ (Y *ᵥ ((y - shift) + b)) i
      rw [sub_add_eq_add_sub, vchange]
      by_cases hi : i = k
      · subst i
        have hk := mul_le_mul_of_nonneg_left (le_abs_self (Y k k)) hδ.le
        nlinarith [hδY]
      · linarith [hy.2 i, mul_nonpos_of_nonpos_of_nonneg (hY i k hi) hδ.le]
  have hsum : (∑ i, z i) = (∑ i, y i) - δ := by
    simp [z, shift, Finset.sum_sub_distrib]
  linarith [hopt z hz]

/-- The positive and negative parts of the LP output solve the split equation. -/
theorem optimal_solves_split_equation {n : ℕ}
    (P Q X Y : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (hPY : P * Y = 1) (hQX : Q * X = 1)
    (hX : ∀ i j, i ≠ j → X i j ≤ 0) (hY : ∀ i j, i ≠ j → Y i j ≤ 0)
    (hy : Feasible X Y b y)
    (hopt : ∀ z, Feasible X Y b z → (∑ i, y i) ≤ ∑ i, z i) :
    let x := Y *ᵥ (y + b) - X *ᵥ y
    P *ᵥ (fun i => max (x i) 0) - Q *ᵥ (fun i => max (-x i) 0) = b := by
  dsimp only
  have h := optimal_complementarity X Y b y hX hY hy hopt
  have pos : (fun i => max ((Y *ᵥ (y + b) - X *ᵥ y) i) 0) = Y *ᵥ (y + b) := by
    funext i
    change max ((Y *ᵥ (y + b)) i - (X *ᵥ y) i) 0 = (Y *ᵥ (y + b)) i
    rcases mul_eq_zero.mp (h i) with hv | hu
    · rw [hv, sub_zero, max_eq_left (hy.2 i)]
    · rw [hu, zero_sub, max_eq_right (neg_nonpos.mpr (hy.1 i))]
  have neg : (fun i => max (-(Y *ᵥ (y + b) - X *ᵥ y) i) 0) = X *ᵥ y := by
    funext i
    change max (-((Y *ᵥ (y + b)) i - (X *ᵥ y) i)) 0 = (X *ᵥ y) i
    rcases mul_eq_zero.mp (h i) with hv | hu
    · rw [hv, sub_zero, max_eq_right (neg_nonpos.mpr (hy.2 i))]
    · rw [hu, zero_sub, neg_neg, max_eq_left (hy.1 i)]
  rw [pos, neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPY, hQX,
    Matrix.one_mulVec, Matrix.one_mulVec]
  abel

#print axioms optimal_complementarity
#print axioms optimal_solves_split_equation


abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def ColumnMix {n : ℕ} (P Q : Mat n) (t : Vec n) : Mat n :=
  fun i j => (1 - t j) * P i j + t j * Q i j

private def SplitCone {n : ℕ} (P Q : Mat n) : Set (Vec n) :=
  {x | ∃ u v : Vec n, 0 ≤ u ∧ 0 ≤ v ∧ P *ᵥ u - Q *ᵥ v = x}

private theorem splitCone_convex {n : ℕ} (P Q : Mat n) : Convex ℝ (SplitCone P Q) := by
  rintro x ⟨u, v, hu, hv, rfl⟩ y ⟨z, w, hz, hw, rfl⟩ a b ha hb _
  refine ⟨a • u + b • z, a • v + b • w,
    add_nonneg (smul_nonneg ha hu) (smul_nonneg hb hz),
    add_nonneg (smul_nonneg ha hv) (smul_nonneg hb hw), ?_⟩
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
  abel

private theorem splitCone_interior {n : ℕ} (P Q : Mat n) (hP : IsUnit P.det) :
    (interior (SplitCone P Q)).Nonempty := by
  let U : Set (Vec n) := {x | ∀ i, 0 < (P⁻¹ *ᵥ x) i}
  have hopen : IsOpen U := by
    have heq : U = ⋂ i : Fin n, {x | 0 < (P⁻¹ *ᵥ x) i} := by
      ext x
      simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp
        (continuous_const.matrix_mulVec continuous_id))
  have hsub : U ⊆ SplitCone P Q := by
    intro x hx
    refine ⟨P⁻¹ *ᵥ x, 0, fun i => (hx i).le, le_rfl, ?_⟩
    rw [Matrix.mulVec_zero, sub_zero, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP,
      Matrix.one_mulVec]
  refine ⟨P *ᵥ (fun _ => 1), interior_maximal hsub hopen ?_⟩
  intro i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec]
  exact zero_lt_one

private theorem splitCone_smul {n : ℕ} {P Q : Mat n} {x : Vec n} (hx : x ∈ SplitCone P Q)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ SplitCone P Q := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hx
  refine ⟨t • u, t • v, smul_nonneg ht hu, smul_nonneg ht hv, ?_⟩
  simp [Matrix.mulVec_smul, smul_sub]

/-- Columnwise regularity gives feasibility of the nonnegative split system
for every right-hand side. Use a separating functional to construct a
singular column blend if the cone does not fill the whole space. -/
theorem feasible_split_of_regular_cols {n : ℕ} (P Q : Mat n)
    (hreg : ∀ t : Vec n, (∀ j, 0 ≤ t j ∧ t j ≤ 1) → IsUnit (ColumnMix P Q t).det)
    (b : Vec n) : ∃ u v : Vec n, 0 ≤ u ∧ 0 ≤ v ∧ P *ᵥ u - Q *ᵥ v = b := by
  classical
  change b ∈ SplitCone P Q
  by_contra hb
  have hP : IsUnit P.det := by
    have hp := hreg 0 (by simp)
    have hh : ColumnMix P Q 0 = P := by
      ext i j
      simp [ColumnMix]
    rwa [hh] at hp
  obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (splitCone_convex P Q) (fun h => hb (interior_subset h)) (splitCone_interior P Q hP)
  have hnonpos x (hx : x ∈ SplitCone P Q) : f x ≤ 0 := by
    by_contra! hpos
    let t := (max (f b) 0 + 1) / f x
    have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
    have h := hle _ (splitCone_smul hx ht)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h
    linarith [le_max_left (f b) 0]
  let p (j : Fin n) : ℝ := f (fun i => P i j)
  let q (j : Fin n) : ℝ := f (fun i => Q i j)
  have hp j : p j ≤ 0 := by
    apply hnonpos
    refine ⟨Pi.single j 1, 0, ?_, le_rfl, ?_⟩
    · intro i
      by_cases h : i = j <;> simp [Pi.single, h]
    · simp [Matrix.col, Matrix.transpose]
      rfl
  have hq j : 0 ≤ q j := by
    have hn : f (-(fun i => Q i j)) ≤ 0 := by
      apply hnonpos
      refine ⟨0, Pi.single j 1, le_rfl, ?_, ?_⟩
      · intro i
        by_cases h : i = j <;> simp [Pi.single, h]
      · simp [Matrix.col, Matrix.transpose]
        rfl
    rw [map_neg] at hn
    exact neg_nonpos.mp hn
  have hzero (j : Fin n) : ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (1 - t) * p j + t * q j = 0 := by
    by_cases h : p j = q j
    · exact ⟨0, by simp, by have := (hq j); linarith [hp j]⟩
    · let t := -p j / (q j - p j)
      have hd : 0 < q j - p j :=
        sub_pos.mpr (lt_of_le_of_ne ((hp j).trans (hq j)) h)
      have ht : t * (q j - p j) = -p j := div_mul_cancel₀ _ hd.ne'
      exact ⟨t, ⟨div_nonneg (neg_nonneg.mpr (hp j)) hd.le,
        (div_le_one hd).mpr (by linarith [hq j])⟩, by nlinarith⟩
  choose t ht hlin using hzero
  let M := ColumnMix P Q t
  have hM : IsUnit M.det := hreg t ht
  have heach (j : Fin n) : f (fun i => M i j) = 0 := by
    change f ((1 - t j) • (fun i => P i j) + t j • (fun i => Q i j)) = 0
    simpa only [map_add, map_smul, smul_eq_mul] using hlin j
  have hfs : ∀ x, f x = 0 := by
    intro x
    let z := M⁻¹ *ᵥ x
    have hx : M *ᵥ z = x := by
      simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM]
    rw [← hx]
    have hh : M *ᵥ z = ∑ j : Fin n, z j • (fun i => M i j) := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    simp [hh, heach]
  exact hf (ContinuousLinearMap.ext hfs)

/-- The LP has a minimizer whenever it is feasible and all feasible
vectors are entrywise nonnegative. -/
theorem exists_optimum_of_nonnegative_feasible {n : ℕ} (X Y : Mat n) (b y₀ : Vec n)
    (hy₀ : Feasible X Y b y₀) (hnonneg : ∀ y, Feasible X Y b y → 0 ≤ y) :
    ∃ y, Feasible X Y b y ∧ ∀ z, Feasible X Y b z → (∑ i, y i) ≤ ∑ i, z i := by
  classical
  let total (y : Vec n) : ℝ := ∑ i, y i
  let B := total y₀
  let F : Set (Vec n) := {y | Feasible X Y b y}
  let K : Set (Vec n) := Icc 0 (fun _ => B) ∩ F
  have hclosed : IsClosed F := by
    have heq : F = (⋂ i : Fin n, {y | 0 ≤ (X *ᵥ y) i}) ∩
        ⋂ i : Fin n, {y | 0 ≤ (Y *ᵥ (y + b)) i} := by
      ext y
      simp [F, Feasible]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun i => ?_)
    · exact isClosed_le continuous_const ((continuous_apply i).comp
          (continuous_const.matrix_mulVec continuous_id))
    · exact isClosed_le continuous_const ((continuous_apply i).comp
          (continuous_const.matrix_mulVec (continuous_id.add continuous_const)))
  have hK : IsCompact K := isCompact_Icc.inter_right hclosed
  have hmem y (hy : Feasible X Y b y) (hB : total y ≤ B) : y ∈ K := by
    have hy' := hnonneg y hy
    refine ⟨⟨hy', fun i => le_trans ?_ hB⟩, hy⟩
    exact Finset.single_le_sum (f := y) (fun j _ => hy' j) (Finset.mem_univ i)
  have hc : Continuous total := continuous_finsetSum _ fun i _ => continuous_apply i
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨y₀, hmem y₀ hy₀ le_rfl⟩ hc.continuousOn
  refine ⟨y, hy.2, fun z hz => ?_⟩
  by_cases h : total z ≤ B
  · exact hmin (hmem z hz h)
  · exact (hmin (hmem y₀ hy₀ le_rfl)).trans (le_of_not_ge h)

/-- The interval's columnwise regularity gives a feasible point. The inverse
and entrywise sign assumptions give a compact feasible sublevel set. -/
theorem exists_optimum_of_regular_cols {n : ℕ} (P Q : Mat n) (b : Vec n)
    (hreg : ∀ t : Vec n, (∀ j, 0 ≤ t j ∧ t j ≤ 1) → IsUnit (ColumnMix P Q t).det)
    (hQ : ∀ i j, 0 ≤ Q i j) :
    ∃ y, Feasible Q⁻¹ P⁻¹ b y ∧ ∀ z, Feasible Q⁻¹ P⁻¹ b z →
      (∑ i, y i) ≤ ∑ i, z i := by
  obtain ⟨u, v, hu, hv, huv⟩ := feasible_split_of_regular_cols P Q hreg b
  have hPdet : IsUnit P.det := by
    have heq : ColumnMix P Q 0 = P := by ext i j; simp [ColumnMix]
    exact heq ▸ hreg 0 (by simp)
  have hQdet : IsUnit Q.det := by
    have heq : ColumnMix P Q 1 = Q := by ext i j; simp [ColumnMix]
    exact heq ▸ hreg 1 (by simp)
  have heq : Q *ᵥ v + b = P *ᵥ u := by rw [← huv]; abel
  have hfeas : Feasible Q⁻¹ P⁻¹ b (Q *ᵥ v) := by
    constructor
    · intro i
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec]
      exact hv i
    · intro i
      rw [heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mulVec]
      exact hu i
  apply exists_optimum_of_nonnegative_feasible Q⁻¹ P⁻¹ b _ hfeas
  intro y hy i
  have hy_eq : Q *ᵥ (Q⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mulVec]
  rw [← hy_eq]
  change 0 ≤ ∑ j, Q i j * (Q⁻¹ *ᵥ y) j
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hQ i j) (hy.1 j)

#print axioms feasible_split_of_regular_cols
#print axioms exists_optimum_of_regular_cols


def InBox {n : ℕ} (L U A : Mat n) : Prop :=
  ∀ i j, L i j ≤ A i j ∧ A i j ≤ U i j

def IntervalSolution {n : ℕ} (L U : Mat n) (l u x : Vec n) : Prop :=
  ∃ A, InBox L U A ∧ ∀ i, l i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ u i

private def posPart {n : ℕ} (x : Vec n) : Vec n := fun i => max (x i) 0
private def negPart {n : ℕ} (x : Vec n) : Vec n := fun i => max (-x i) 0
private def splitMap {n : ℕ} (P Q : Mat n) (x : Vec n) : Vec n :=
  P *ᵥ posPart x - Q *ᵥ negPart x

private theorem posPart_sub_negPart (q : ℝ) : max q 0 - max (-q) 0 = q := by
  rcases le_total q 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

private theorem splitMap_secant {n : ℕ} (P Q : Mat n) (x y : Vec n) :
    ∃ t : Vec n, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      splitMap P Q y - splitMap P Q x = ColumnMix P Q t *ᵥ (y - x) := by
  have hcoeff (a b : ℝ) : ∃ s : ℝ, (0 ≤ s ∧ s ≤ 1) ∧
      max b 0 - max a 0 = s * (b - a) := by
    have hbound {u v : ℝ} (h : u < v) :
        0 ≤ max v 0 - max u 0 ∧ max v 0 - max u 0 ≤ v - u := by
      refine ⟨sub_nonneg.mpr (max_le_max h.le le_rfl), ?_⟩
      rcases le_total v 0 with hv | hv
      · rw [max_eq_right hv, max_eq_right (h.le.trans hv)]
        linarith
      · rw [max_eq_left hv]
        linarith [le_max_left u 0]
    rcases lt_trichotomy a b with h | rfl | h
    · have hd : 0 < b - a := sub_pos.mpr h
      refine ⟨(max b 0 - max a 0) / (b - a), ⟨div_nonneg (hbound h).1 hd.le,
        (div_le_one hd).mpr (hbound h).2⟩, (div_mul_cancel₀ _ hd.ne').symm⟩
    · exact ⟨0, by simp⟩
    · have hd : 0 < a - b := sub_pos.mpr h
      refine ⟨(max a 0 - max b 0) / (a - b), ⟨div_nonneg (hbound h).1 hd.le,
        (div_le_one hd).mpr (hbound h).2⟩, ?_⟩
      have heq := div_mul_cancel₀ (max a 0 - max b 0) hd.ne'
      linarith only [heq, show b - a = -(a - b) by ring]
  classical
  choose s hs heq using fun i => hcoeff (x i) (y i)
  refine ⟨fun i => 1 - s i, fun i => ⟨sub_nonneg.mpr (hs i).2, by linarith [(hs i).1]⟩, ?_⟩
  have hn i : negPart y i - negPart x i = (s i - 1) * (y i - x i) := by
    simp only [negPart]
    linarith only [posPart_sub_negPart (y i), posPart_sub_negPart (x i), heq i]
  ext i
  change ((P *ᵥ posPart y) i - (Q *ᵥ negPart y) i) -
      ((P *ᵥ posPart x) i - (Q *ᵥ negPart x) i) = _
  rw [sub_sub_sub_comm]
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
  change (∑ j, P i j * (posPart y j - posPart x j)) -
      (∑ j, Q i j * (negPart y j - negPart x j)) =
      ∑ j, ColumnMix P Q (fun i => 1 - s i) i j * (y j - x j)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hn]
  change P i j * (max (y j) 0 - max (x j) 0) - Q i j * ((s j - 1) * (y j - x j)) = _
  rw [heq]
  simp only [ColumnMix]
  ring

/-- Select the lower row product in the distinguished row and the upper
row product in the other rows for maximization, with choices reversed for
minimization. -/
private def lowRow {n : ℕ} (k i : Fin n) (upper : Bool) : Bool :=
  if i = k then upper else !upper

private def pairP {n : ℕ} (L U : Mat n) (k : Fin n) (upper : Bool) : Mat n :=
  fun i j => if lowRow k i upper then L i j else U i j

private def pairQ {n : ℕ} (L U : Mat n) (k : Fin n) (upper : Bool) : Mat n :=
  fun i j => if lowRow k i upper then U i j else L i j

private def endpointRhs {n : ℕ} (l u : Vec n) (k : Fin n) (upper : Bool) : Vec n :=
  fun i => if lowRow k i upper then u i else l i

private theorem mix_inBox {n : ℕ} {L U P Q : Mat n} (hP : InBox L U P)
    (hQ : InBox L U Q) {t : Vec n} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    InBox L U (ColumnMix P Q t) := by
  intro i j
  have ha : 0 ≤ 1 - t j := sub_nonneg.mpr (ht j).2
  have hb := (ht j).1
  constructor
  · calc
      L i j = (1 - t j) * L i j + t j * L i j := by ring
      _ ≤ ColumnMix P Q t i j := add_le_add
        (mul_le_mul_of_nonneg_left (hP i j).1 ha)
        (mul_le_mul_of_nonneg_left (hQ i j).1 hb)
  · calc
      ColumnMix P Q t i j ≤ (1 - t j) * U i j + t j * U i j := add_le_add
        (mul_le_mul_of_nonneg_left (hP i j).2 ha)
        (mul_le_mul_of_nonneg_left (hQ i j).2 hb)
      _ = U i j := by ring

private theorem inBox_pair {n : ℕ} {L U : Mat n} (horder : ∀ i j, L i j ≤ U i j)
    (k : Fin n) (upper : Bool) :
    InBox L U (pairP L U k upper) ∧ InBox L U (pairQ L U k upper) := by
  constructor <;> intro i j <;> cases h : lowRow k i upper <;>
    simp [pairP, pairQ, h, horder]

private theorem splitMap_row_bound {n : ℕ} {L U : Mat n} {l u z : Vec n}
    (hz : IntervalSolution L U l u z) (k i : Fin n) (upper : Bool) :
    let h := splitMap (pairP L U k upper) (pairQ L U k upper) z i
    if lowRow k i upper then h ≤ u i else l i ≤ h := by
  rcases hz with ⟨A, hA, hb⟩
  have hv j : z j = posPart z j - negPart z j := (posPart_sub_negPart _).symm
  have hpos j : 0 ≤ posPart z j := le_max_right _ _
  have hneg j : 0 ≤ negPart z j := le_max_right _ _
  have ha : (A *ᵥ z) i = ∑ j, (A i j * posPart z j - A i j * negPart z j) := by
    change (∑ j, A i j * z j) = _
    apply Finset.sum_congr rfl
    intro j _
    calc
      A i j * z j = A i j * (posPart z j - negPart z j) := congrArg (A i j * ·) (hv j)
      _ = _ := mul_sub _ _ _
  dsimp only
  change if lowRow k i upper then
      ((∑ j, pairP L U k upper i j * posPart z j) -
        ∑ j, pairQ L U k upper i j * negPart z j) ≤ u i
    else l i ≤ ((∑ j, pairP L U k upper i j * posPart z j) -
        ∑ j, pairQ L U k upper i j * negPart z j)
  rw [← Finset.sum_sub_distrib]
  cases hrow : lowRow k i upper
  · simp only [Bool.false_eq_true, ite_false, pairP, pairQ, hrow]
    refine (hb i).1.trans ?_
    rw [ha]
    exact Finset.sum_le_sum fun j _ => sub_le_sub
      (mul_le_mul_of_nonneg_right (hA i j).2 (hpos j))
      (mul_le_mul_of_nonneg_right (hA i j).1 (hneg j))
  · simp only [ite_true, pairP, pairQ, hrow]
    refine le_trans ?_ (hb i).2
    rw [ha]
    exact Finset.sum_le_sum fun j _ => sub_le_sub
      (mul_le_mul_of_nonneg_right (hA i j).1 (hpos j))
      (mul_le_mul_of_nonneg_right (hA i j).2 (hneg j))

/-- A solution of a selected equation is attained within the original interval. -/
private theorem splitMap_solution_attained {n : ℕ} {L U : Mat n} {l u x : Vec n}
    (horder : ∀ i j, L i j ≤ U i j) (hrhs : ∀ i, l i ≤ u i)
    {k : Fin n} {upper : Bool}
    (hx : splitMap (pairP L U k upper) (pairQ L U k upper) x =
      endpointRhs l u k upper) : IntervalSolution L U l u x := by
  classical
  let P := pairP L U k upper
  let Q := pairQ L U k upper
  let A : Mat n := fun i j => if 0 ≤ x j then P i j else Q i j
  obtain ⟨hP, hQ⟩ := inBox_pair horder k upper
  refine ⟨A, fun i j => ?_, fun i => ?_⟩
  · by_cases h : 0 ≤ x j <;> simp [A, h, P, Q, hP i j, hQ i j]
  have heq : (A *ᵥ x) i = splitMap P Q x i := by
    change (∑ j, A i j * x j) = (∑ j, P i j * posPart x j) - ∑ j, Q i j * negPart x j
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 ≤ x j
    · simp [A, h, posPart, negPart]
    · have hn := le_of_not_ge h
      rw [show A i j = Q i j by simp [A, h]]
      simp [posPart, negPart, max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
  rw [heq, show splitMap P Q x i = endpointRhs l u k upper i from congrFun hx i]
  cases h : lowRow k i upper <;> simp [endpointRhs, h, hrhs i]


private theorem inverse_diag_nonneg {n : ℕ} {A : Mat n} (hd : IsUnit A.det)
    (hA : ∀ i j, 0 ≤ A i j) (hn : ∀ i j, i ≠ j → A⁻¹ i j ≤ 0) (i : Fin n) :
    0 ≤ A⁻¹ i i := by
  by_contra! hi
  have hs : (A⁻¹ * A) i i ≤ 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_nonpos
    intro j _
    by_cases h : i = j
    · subst j
      exact mul_nonpos_of_nonpos_of_nonneg hi.le (hA i i)
    · exact mul_nonpos_of_nonpos_of_nonneg (hn i j h) (hA j i)
  rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_apply_eq] at hs
  exact (not_le_of_gt zero_lt_one) hs

/-- The chosen LP attains the desired coordinate endpoint and bounds all
solutions, in either optimization direction. -/
theorem coordinate_endpoint_of_lp {n : ℕ} (L U : Mat n) (l u : Vec n)
    (horder : ∀ i j, L i j ≤ U i j) (hrhs : ∀ i, l i ≤ u i)
    (hbox : ∀ A, InBox L U A →
      IsUnit A.det ∧ (∀ i j, 0 ≤ A i j) ∧ ∀ i j, i ≠ j → A⁻¹ i j ≤ 0)
    (k : Fin n) (upper : Bool) :
    let P := pairP L U k upper
    let Q := pairQ L U k upper
    let b := endpointRhs l u k upper
    ∃ y, Feasible Q⁻¹ P⁻¹ b y ∧ (∀ z, Feasible Q⁻¹ P⁻¹ b z → (∑ i, y i) ≤ ∑ i, z i) ∧
      let x := P⁻¹ *ᵥ (y + b) - Q⁻¹ *ᵥ y
      IntervalSolution L U l u x ∧
        ∀ z, IntervalSolution L U l u z → if upper then z k ≤ x k else x k ≤ z k := by
  classical
  dsimp only
  let P := pairP L U k upper
  let Q := pairQ L U k upper
  let b := endpointRhs l u k upper
  obtain ⟨hPin, hQin⟩ := inBox_pair horder k upper
  obtain ⟨hPdet, -, hPoff⟩ := hbox P hPin
  obtain ⟨hQdet, hQnonneg, hQoff⟩ := hbox Q hQin
  have hcols t ht : IsUnit (ColumnMix P Q t).det :=
    (hbox _ (mix_inBox hPin hQin ht)).1
  obtain ⟨y, hy, hopt⟩ := exists_optimum_of_regular_cols P Q b hcols hQnonneg
  let x := P⁻¹ *ᵥ (y + b) - Q⁻¹ *ᵥ y
  have hx : splitMap P Q x = b :=
    optimal_solves_split_equation P Q Q⁻¹ P⁻¹ b y (Matrix.mul_nonsing_inv _ hPdet)
      (Matrix.mul_nonsing_inv _ hQdet) hQoff hPoff hy hopt
  refine ⟨y, hy, hopt, splitMap_solution_attained horder hrhs hx, ?_⟩
  intro z hz
  change if upper then z k ≤ x k else x k ≤ z k
  obtain ⟨t, ht, hsec⟩ := splitMap_secant P Q x z
  let M := ColumnMix P Q t
  obtain ⟨hdet, hMn, hMo⟩ := hbox M (mix_inBox hPin hQin ht)
  have hMd := inverse_diag_nonneg hdet hMn hMo k
  let r := splitMap P Q z - b
  have heq : z - x = M⁻¹ *ᵥ r := by
    change z - x = M⁻¹ *ᵥ (splitMap P Q z - b)
    rw [← hx, hsec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hs (i : Fin n) : if lowRow k i upper then r i ≤ 0 else 0 ≤ r i := by
    have hh := splitMap_row_bound hz k i upper
    change (if lowRow k i upper then
      splitMap P Q z i - b i ≤ 0 else 0 ≤ splitMap P Q z i - b i)
    cases h : lowRow k i upper
    · simp only [h, Bool.false_eq_true, ite_false] at hh ⊢
      exact sub_nonneg.mpr (by simpa [b, endpointRhs, h] using hh)
    · simp only [h, ite_true] at hh ⊢
      exact sub_nonpos.mpr (by simpa [b, endpointRhs, h] using hh)
  have hk : z k - x k = ∑ j, M⁻¹ k j * r j := congrFun heq k
  cases upper with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply sub_nonneg.mp
    rw [hk]
    apply Finset.sum_nonneg
    intro j _
    by_cases hj : j = k
    · subst j
      exact mul_nonneg hMd (by simpa [lowRow] using hs k)
    · exact mul_nonneg_of_nonpos_of_nonpos (hMo k j (Ne.symm hj))
        (by simpa [lowRow, hj] using hs j)
  | true =>
    simp only [ite_true]
    apply sub_nonpos.mp
    rw [hk]
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j = k
    · subst j
      exact mul_nonpos_of_nonneg_of_nonpos hMd (by simpa [lowRow] using hs k)
    · exact mul_nonpos_of_nonpos_of_nonneg (hMo k j (Ne.symm hj))
        (by simpa [lowRow, hj] using hs j)

#print axioms coordinate_endpoint_of_lp


def SplitFeasible {n : ℕ} (P Q : Mat n) (b u v : Vec n) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ P *ᵥ u - Q *ᵥ v = b

def SplitOptimal {n : ℕ} (P Q : Mat n) (b _u v : Vec n) : Prop :=
  ∀ u' v', SplitFeasible P Q b u' v' →
    (∑ i, (Q *ᵥ v) i) ≤ ∑ i, (Q *ᵥ v') i

private theorem splitMap_injective_of_regular_cols {n : ℕ} (P Q : Mat n)
    (hreg : ∀ t : Vec n, (∀ j, 0 ≤ t j ∧ t j ≤ 1) → IsUnit (ColumnMix P Q t).det) :
    Function.Injective (splitMap P Q) := by
  intro x y he
  obtain ⟨t, ht, h⟩ := splitMap_secant P Q x y
  rw [he, sub_self] at h
  exact (sub_eq_zero.mp
    (Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp (hreg t ht)) h.symm)).symm

/-- The interval endpoint program can use the endpoint matrices themselves
as LP coefficients. Represent the output as nonnegative positive and
negative parts, without computing inverse matrices on the input tape. -/
theorem coordinate_endpoint_of_split_optimum {n : ℕ} (L U : Mat n) (l u : Vec n)
    (horder : ∀ i j, L i j ≤ U i j) (hrhs : ∀ i, l i ≤ u i)
    (hbox : ∀ A, InBox L U A →
      IsUnit A.det ∧ (∀ i j, 0 ≤ A i j) ∧ ∀ i j, i ≠ j → A⁻¹ i j ≤ 0)
    (k : Fin n) (upper : Bool) (u₀ v₀ : Vec n) :
    let P := pairP L U k upper
    let Q := pairQ L U k upper
    let b := endpointRhs l u k upper
    SplitFeasible P Q b u₀ v₀ →
    SplitOptimal P Q b u₀ v₀ →
      IntervalSolution L U l u (u₀ - v₀) ∧
        ∀ z, IntervalSolution L U l u z →
          if upper then z k ≤ (u₀ - v₀) k else (u₀ - v₀) k ≤ z k := by
  classical
  dsimp only
  intro hfeas hopt
  let P := pairP L U k upper
  let Q := pairQ L U k upper
  let b := endpointRhs l u k upper
  obtain ⟨hPin, hQin⟩ := inBox_pair horder k upper
  obtain ⟨hPdet, -, hPoff⟩ := hbox P hPin
  obtain ⟨hQdet, -, hQoff⟩ := hbox Q hQin
  let y₀ := Q *ᵥ v₀
  have hpos : Q⁻¹ *ᵥ y₀ = v₀ := by
    rw [show y₀ = Q *ᵥ v₀ from rfl, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet,
      Matrix.one_mulVec]
  have hsplit_eq : y₀ + b = P *ᵥ u₀ := by
    have he : P *ᵥ u₀ - Q *ᵥ v₀ = b := hfeas.2.2
    rw [← he]
    change Q *ᵥ v₀ + (P *ᵥ u₀ - Q *ᵥ v₀) = _
    abel
  have hneg : P⁻¹ *ᵥ (y₀ + b) = u₀ := by
    rw [hsplit_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mulVec]
  have hy₀ : Feasible Q⁻¹ P⁻¹ b y₀ := by
    constructor
    · intro i
      rw [hpos]
      exact hfeas.2.1 i
    · intro i
      rw [hneg]
      exact hfeas.1 i
  have hopt_y : ∀ y, Feasible Q⁻¹ P⁻¹ b y → (∑ i, y₀ i) ≤ ∑ i, y i := by
    intro y hy
    let u₁ := P⁻¹ *ᵥ (y + b)
    let v₁ := Q⁻¹ *ᵥ y
    have hu₁ : P *ᵥ u₁ = y + b := by
      rw [show u₁ = P⁻¹ *ᵥ (y+b) from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPdet,
        Matrix.one_mulVec]
    have hv₁ : Q *ᵥ v₁ = y := by
      rw [show v₁ = Q⁻¹ *ᵥ y from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQdet,
        Matrix.one_mulVec]
    have hspl : SplitFeasible P Q b u₁ v₁ := ⟨hy.2, hy.1, by rw [hu₁, hv₁]; abel⟩
    have hh := hopt u₁ v₁ hspl
    change (∑ i, (Q *ᵥ v₀) i) ≤ ∑ i, (Q *ᵥ v₁) i at hh
    rwa [hv₁] at hh
  have hx₀ : splitMap P Q (u₀-v₀) = b := by
    have hh := optimal_solves_split_equation P Q Q⁻¹ P⁻¹ b y₀ (Matrix.mul_nonsing_inv _ hPdet)
      (Matrix.mul_nonsing_inv _ hQdet) hQoff hPoff hy₀ hopt_y
    change splitMap P Q (P⁻¹ *ᵥ (y₀ + b) - Q⁻¹ *ᵥ y₀) = b at hh
    rwa [hneg, hpos] at hh
  obtain ⟨y, hy, hopt', hsol, hendpoint⟩ := coordinate_endpoint_of_lp L U l u horder hrhs hbox k upper
  let x := P⁻¹ *ᵥ (y+b) - Q⁻¹ *ᵥ y
  have hx : splitMap P Q x = b :=
    optimal_solves_split_equation P Q Q⁻¹ P⁻¹ b y (Matrix.mul_nonsing_inv _ hPdet)
      (Matrix.mul_nonsing_inv _ hQdet) hQoff hPoff hy hopt'
  have hinj := splitMap_injective_of_regular_cols P Q
    (fun t ht => (hbox _ (mix_inBox hPin hQin ht)).1)
  have hxx : u₀ - v₀ = x := hinj (hx₀.trans hx.symm)
  rw [hxx]
  exact ⟨hsol, hendpoint⟩

#print axioms coordinate_endpoint_of_split_optimum

/-- A dual lower bound for the LP with nonnegative variables `u` and `v`.
The equality constraint is `P u - Q v = b` and the cost is `sum (Q v)`. -/
def SplitDual {n : ℕ} (P Q : Mat n) (yDual : Vec n) : Prop :=
  (∀ j, ∑ i, yDual i * P i j ≤ 0) ∧
  (∀ j, ∑ i, (-yDual i) * Q i j ≤ ∑ i, Q i j)

theorem split_dual_lower_bound {n : ℕ} (P Q : Mat n) (b u v yDual : Vec n)
    (feasible : SplitFeasible P Q b u v) (dual : SplitDual P Q yDual) :
    (∑ i, yDual i * b i) ≤ ∑ i, (Q *ᵥ v) i := by
  have hbalance (i : Fin n) : b i = (P *ᵥ u) i - (Q *ᵥ v) i :=
    (congrFun feasible.2.2 i).symm
  have pairing (D : Mat n) (w c : Vec n) :
      (∑ i, c i * (D *ᵥ w) i) = ∑ j, (∑ i, c i * D i j) * w j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have lhs :
      (∑ i, yDual i * b i) =
        (∑ j, (∑ i, yDual i * P i j) * u j) +
        ∑ j, (∑ i, -yDual i * Q i j) * v j := by
    calc
      _ = (∑ i, yDual i * (P *ᵥ u) i) + (∑ i, (-yDual) i * (Q *ᵥ v) i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hbalance, Pi.neg_apply]
        ring
      _ = _ := by rw [pairing P u yDual, pairing Q v (-yDual)]; rfl
  have rhs :
      (∑ j, (∑ i, Q i j) * v j) = ∑ i, (Q *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [lhs, ← rhs]
  have first : (∑ j, (∑ i, yDual i * P i j) * u j) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (dual.1 j) (feasible.1 j)
  have second : (∑ j, (∑ i, -yDual i * Q i j) * v j) ≤ ∑ j, (∑ i, Q i j) * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (dual.2 j) (feasible.2.1 j)
  linarith

theorem split_optimal_of_equal_dual {n : ℕ} (P Q : Mat n) (b u v yDual : Vec n)
    (dual : SplitDual P Q yDual) (equalValue : (∑ i, yDual i * b i) = ∑ i, (Q *ᵥ v) i) :
    SplitOptimal P Q b u v := by
  intro u' v' feasible
  rw [← equalValue]
  exact split_dual_lower_bound P Q b u' v' yDual feasible dual


open NLA.Computation.BinaryEncoding

private def realVector {n : ℕ} (x : Fin n → ℚ) : Vec n := fun i => x i
private def realMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Mat n := fun i j => A i j

private theorem solution_iff {a : IntervalInput} {x : Vec a.n} :
    NLA.Statements.IV05.IsSolution a x ↔
      IntervalSolution (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix)
        (realVector a.lowerRhs) (realVector a.upperRhs) x := by
  constructor
  · rintro ⟨A, b, hA, hb, he⟩
    refine ⟨A, hA, fun i => ?_⟩
    change (a.lowerRhs i : ℝ) ≤ (∑ j, A i j * x j) ∧
      (∑ j, A i j * x j) ≤ (a.upperRhs i : ℝ)
    rw [he i]
    exact hb i
  · rintro ⟨A, hA, h⟩
    exact ⟨A, A *ᵥ x, hA, h, fun _ => rfl⟩

/-- Rational primal and dual LP data for one of the exact interval endpoint
programs. The finite equalities and inequalities are interpreted in ℝ. -/
structure EndpointCertificate (a : IntervalInput) (k : Fin a.n) (upper : Bool) where
  positive : Fin a.n → ℚ
  negative : Fin a.n → ℚ
  multiplier : Fin a.n → ℚ
  feasible :
    let P := pairP (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper
    let Q := pairQ (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper
    let b := endpointRhs (realVector a.lowerRhs) (realVector a.upperRhs) k upper
    SplitFeasible P Q b (realVector positive) (realVector negative)
  dual :
    SplitDual (pairP (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper)
      (pairQ (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper)
      (realVector multiplier)
  equalValue :
    let Q := pairQ (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper
    let b := endpointRhs (realVector a.lowerRhs) (realVector a.upperRhs) k upper
    (∑ i, (multiplier i : ℝ) * b i) = ∑ i, (Q *ᵥ realVector negative) i

def EndpointCertificate.value {a : IntervalInput} {k : Fin a.n} {upper : Bool}
    (cert : EndpointCertificate a k upper) : ℚ := cert.positive k - cert.negative k

theorem endpoint_certificate_sound {a : IntervalInput} (promise : NLA.Statements.IV05.InputPromise a)
    {k : Fin a.n} {upper : Bool} (cert : EndpointCertificate a k upper) :
    (∃ x : Vec a.n, NLA.Statements.IV05.IsSolution a x ∧ x k = (cert.value : ℝ)) ∧
    ∀ z : Vec a.n, NLA.Statements.IV05.IsSolution a z →
      if upper then z k ≤ (cert.value : ℝ) else (cert.value : ℝ) ≤ z k := by
  let L := realMatrix a.lowerMatrix
  let U := realMatrix a.upperMatrix
  let l := realVector a.lowerRhs
  let u := realVector a.upperRhs
  have horder (i j : Fin a.n) : L i j ≤ U i j := Rat.cast_le.mpr (promise.2.1.1 i j)
  have hrhs (i : Fin a.n) : l i ≤ u i := Rat.cast_le.mpr (promise.2.1.2 i)
  have hbox (A : Mat a.n) (box : InBox L U A) :
      IsUnit A.det ∧ (∀ i j, 0 ≤ A i j) ∧ ∀ i j, i ≠ j → A⁻¹ i j ≤ 0 := by
    obtain ⟨hd, -, hoff, hnonneg⟩ := promise.2.2 A box
    have hd' := isUnit_iff_ne_zero.mpr hd
    rw [Matrix.nonsing_inv_nonsing_inv _ hd'] at hnonneg
    exact ⟨hd', hnonneg, hoff⟩
  let x := realVector cert.positive - realVector cert.negative
  have xval : x k = (cert.value : ℝ) := by
    simp [x, EndpointCertificate.value, realVector]
  obtain ⟨hs, hb⟩ := coordinate_endpoint_of_split_optimum L U l u horder hrhs hbox
    k upper (realVector cert.positive) (realVector cert.negative) cert.feasible
    (split_optimal_of_equal_dual _ _ _ _ _ _ cert.dual cert.equalValue)
  refine ⟨⟨x, solution_iff.mpr hs, xval⟩, fun z hz => ?_⟩
  rw [← xval]
  exact hb z (solution_iff.mp hz)

theorem exact_hull_of_certificates {a : IntervalInput} (promise : NLA.Statements.IV05.InputPromise a)
    (lower : ∀ i, EndpointCertificate a i false)
    (upper : ∀ i, EndpointCertificate a i true) :
    NLA.Statements.IV05.ExactHull a (fun i => (lower i).value) (fun i => (upper i).value) := by
  intro i
  obtain ⟨lowWitness, lowBound⟩ := endpoint_certificate_sound promise (lower i)
  obtain ⟨highWitness, highBound⟩ := endpoint_certificate_sound promise (upper i)
  exact ⟨fun x hx => ⟨by simpa using lowBound x hx, by simpa using highBound x hx⟩,
    lowWitness, highWitness⟩

#assert_trust kernel exact_hull_of_certificates
#print axioms exact_hull_of_certificates

/-- The two blocks of nonnegative variables and four blocks of inequalities. -/
abbrev LPColumn (n : ℕ) := Sum (Fin n) (Fin n)
abbrev LPRow (n : ℕ) := Sum (LPColumn n) (LPColumn n)

private def rationalP (a : IntervalInput) (k : Fin a.n) (upper : Bool) :
    Matrix (Fin a.n) (Fin a.n) ℚ :=
  fun i j => if lowRow k i upper then a.lowerMatrix i j else a.upperMatrix i j

private def rationalQ (a : IntervalInput) (k : Fin a.n) (upper : Bool) :
    Matrix (Fin a.n) (Fin a.n) ℚ :=
  fun i j => if lowRow k i upper then a.upperMatrix i j else a.lowerMatrix i j

private def rationalB (a : IntervalInput) (k : Fin a.n) (upper : Bool) : Fin a.n → ℚ :=
  fun i => if lowRow k i upper then a.upperRhs i else a.lowerRhs i

def lpMatrix (a : IntervalInput) (k : Fin a.n) (upper : Bool) :
    Matrix (LPRow a.n) (LPColumn a.n) ℚ :=
  let P := rationalP a k upper
  let Q := rationalQ a k upper
  let balance := fun i => Sum.elim (P i) (fun j => -Q i j)
  fun row column => match row with
    | .inl (.inl i) => balance i column
    | .inl (.inr i) => -balance i column
    | .inr j => if column = j then -1 else 0

def lpRhs (a : IntervalInput) (k : Fin a.n) (upper : Bool) : LPRow a.n → ℚ
  | .inl (.inl i) => rationalB a k upper i
  | .inl (.inr i) => -rationalB a k upper i
  | .inr _ => 0

/-- The inequality-form LP maximizes its objective, so the cost has a minus sign. -/
def lpObjective (a : IntervalInput) (k : Fin a.n) (upper : Bool) : LPColumn a.n → ℚ
  | .inl _ => 0
  | .inr j => -(∑ i, rationalQ a k upper i j)

private theorem cast_rationalP {a : IntervalInput} {k : Fin a.n} {upper : Bool} (i j : Fin a.n) :
    (rationalP a k upper i j : ℝ) = pairP (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper i j := by
  cases h : lowRow k i upper <;> simp [rationalP, pairP, realMatrix, h]

private theorem cast_rationalQ {a : IntervalInput} {k : Fin a.n} {upper : Bool} (i j : Fin a.n) :
    (rationalQ a k upper i j : ℝ) = pairQ (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper i j := by
  cases h : lowRow k i upper <;> simp [rationalQ, pairQ, realMatrix, h]

private theorem cast_rationalB {a : IntervalInput} {k : Fin a.n} {upper : Bool} (i : Fin a.n) :
    (rationalB a k upper i : ℝ) = endpointRhs (realVector a.lowerRhs) (realVector a.upperRhs) k upper i := by
  cases h : lowRow k i upper <;> simp [rationalB, endpointRhs, realVector, h]

theorem lp_input_feasible_iff {a : IntervalInput} (k : Fin a.n) (upper : Bool)
    (x : LPColumn a.n → ℝ) :
    let P := pairP (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper
    let Q := pairQ (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper
    let b := endpointRhs (realVector a.lowerRhs) (realVector a.upperRhs) k upper
    (∀ row, ∑ col, (lpMatrix a k upper row col : ℝ) * x col ≤ (lpRhs a k upper row : ℝ)) ↔
      SplitFeasible P Q b (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  dsimp only
  let P := pairP (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper
  let Q := pairQ (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper
  let b := endpointRhs (realVector a.lowerRhs) (realVector a.upperRhs) k upper
  let balance := P *ᵥ (x ∘ Sum.inl) - Q *ᵥ (x ∘ Sum.inr)
  have posRow (i : Fin a.n) :
      (∑ col, (lpMatrix a k upper (.inl (.inl i)) col : ℝ) * x col) = balance i := by
    simp [lpMatrix, Fintype.sum_sum_type, cast_rationalP, cast_rationalQ, balance, P, Q,
      Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, sub_eq_add_neg]
  have negRow (i : Fin a.n) :
      (∑ col, (lpMatrix a k upper (.inl (.inr i)) col : ℝ) * x col) = -balance i := by
    simp [lpMatrix, Fintype.sum_sum_type, cast_rationalP, cast_rationalQ, balance, P, Q,
      Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, sub_eq_add_neg]
  have nonnegativeRow (j : LPColumn a.n) :
      (∑ col, (lpMatrix a k upper (.inr j) col : ℝ) * x col) = -x j := by
    simp [lpMatrix, apply_ite ((↑) : ℚ → ℝ), ite_mul]
  constructor
  · intro h
    have hnonneg (j : LPColumn a.n) : 0 ≤ x j := by
      have hj := h (.inr j)
      simpa [nonnegativeRow, lpRhs] using hj
    refine ⟨fun i => hnonneg (.inl i), fun i => hnonneg (.inr i), funext fun i => ?_⟩
    have hp := h (.inl (.inl i))
    have hn := h (.inl (.inr i))
    rw [posRow] at hp
    rw [negRow] at hn
    simp only [lpRhs, cast_rationalB, Rat.cast_neg] at hp hn
    change balance i = b i
    change balance i ≤ b i at hp
    change -balance i ≤ -b i at hn
    exact le_antisymm hp (neg_le_neg_iff.mp hn)
  · rintro ⟨hpos, hneg, heq⟩ row
    cases row with
    | inl r =>
      cases r with
      | inl i =>
        rw [posRow]
        simp only [lpRhs, cast_rationalB]
        exact le_of_eq (congrFun heq i)
      | inr i =>
        rw [negRow]
        simp only [lpRhs, Rat.cast_neg, cast_rationalB]
        exact le_of_eq (congrArg Neg.neg (congrFun heq i))
    | inr j =>
      rw [nonnegativeRow]
      simp only [lpRhs, Rat.cast_zero, neg_nonpos]
      cases j with
      | inl i => exact hpos i
      | inr i => exact hneg i

theorem lp_input_objective_eq {a : IntervalInput} (k : Fin a.n) (upper : Bool)
    (x : LPColumn a.n → ℝ) :
    (∑ col, (lpObjective a k upper col : ℝ) * x col) =
      -(∑ i, (pairQ (realMatrix a.lowerMatrix) (realMatrix a.upperMatrix) k upper *ᵥ
        (x ∘ Sum.inr)) i) := by
  simp only [lpObjective, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Rat.cast_zero, zero_mul,
    Finset.sum_const_zero, zero_add, Rat.cast_neg, Rat.cast_sum, cast_rationalQ, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm]

#assert_trust kernel lp_input_feasible_iff
#assert_trust kernel lp_input_objective_eq
#print axioms lp_input_feasible_iff
#print axioms lp_input_objective_eq

end IV05

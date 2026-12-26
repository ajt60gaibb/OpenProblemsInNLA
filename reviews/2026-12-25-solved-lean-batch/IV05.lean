import Mathlib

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

end IV05

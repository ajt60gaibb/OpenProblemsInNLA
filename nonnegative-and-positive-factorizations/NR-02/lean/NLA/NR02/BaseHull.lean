import NLA.NR02.BasePotentials

namespace NLA.NR02.LiuBase

open scoped BigOperators
open LiuGraph

def FullSet (L : ℝ) : Set (Vertex → ℝ) :=
  {y | y gaugeNode = 0 ∧ PairFeasible y ∧ ∑ v, y v ≤ L}

theorem fullSet_convex (L : ℝ) : Convex ℝ (FullSet L) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hxpair, hxsum⟩
  rcases hy with ⟨hy0, hypair, hysum⟩
  refine ⟨by simp [hx0, hy0], ?_, ?_⟩
  · intro z
    have hz := add_nonneg (mul_nonneg ha (hxpair z)) (mul_nonneg hb (hypair z))
    unfold rowPair at hz ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith only [hz, congrArg (fun t : ℝ => t * (gamma z.1.1 z.2.1 : ℝ)) hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hxsum ha) (mul_le_mul_of_nonneg_left hysum hb)
    nlinarith only [hsum, congrArg (fun t : ℝ => t * L) hab]

theorem fullPoint_mem {L : ℝ} (hL : 0 ≤ L) (c : Column) : fullPoint L c ∈ FullSet L := by
  refine ⟨gauge_at _, ?_, ?_⟩
  · intro a
    change 0 ≤ rowPair a (gauge (rawPoint L c))
    rw [rowPair_gauge]
    have h : 0 ≤ (gamma a.1.1 a.2.1 : ℝ) +
        (shiftInt c.1 (evenNode a.1) : ℝ) + (shiftInt c.1 (oddNode a.2) : ℝ) := by
      exact_mod_cast shift_pair_nonneg_int c.1 a.1.1 a.2.1 a.1.2 a.2.2
    unfold rowPair rawPoint
    have h₁ : 0 ≤ (if c.2 = some (evenNode a.1) then L else 0) := by split <;> positivity
    have h₂ : 0 ≤ (if c.2 = some (oddNode a.2) then L else 0) := by split <;> positivity
    linarith only [h,h₁,h₂]
  · change ∑ v, gauge (rawPoint L c) v ≤ L
    rw [sum_gauge, sum_rawPoint]
    cases c.2 <;> simp [hL]

def gaugeLin : (Vertex → ℝ) →ₗ[ℝ] (Vertex → ℝ) where
  toFun := gauge
  map_add' x y := by ext v; simp [gauge]; ring
  map_smul' a x := by ext v; simp [gauge]; ring

def triangleWeights (a b : ℝ) (t : Label) : ℝ :=
  if t = 0 then 1 - a - b else if t = 1 then a else b

theorem triangleWeights_sum (a b : ℝ) : ∑ t, triangleWeights a b t = 1 := by
  rw [Fin.sum_univ_three]
  simp [triangleWeights]
  ring

theorem triangleWeights_sum_shift (a b : ℝ) (v : Vertex) :
    ∑ t, triangleWeights a b t * (shiftInt t v : ℝ) =
      a * (shiftInt 1 v : ℝ) + b * (shiftInt 2 v : ℝ) := by
  rw [Fin.sum_univ_three]
  simp [triangleWeights, show shiftInt 0 v = 0 from rfl]

noncomputable def simplexWeights (L : ℝ) (u : Vertex → ℝ) : Option Vertex → ℝ
  | none => 1 - (∑ v, u v) / L
  | some v => u v / L

theorem simplexWeights_sum (L : ℝ) (u : Vertex → ℝ) :
    ∑ o, simplexWeights L u o = 1 := by
  rw [Fintype.sum_option]
  simp only [simplexWeights, Finset.sum_div]
  ring

theorem simplexWeights_sum_mark {L : ℝ} (hL : 0 < L) (u : Vertex → ℝ) (v : Vertex) :
    ∑ o, simplexWeights L u o * (if o = some v then L else 0) = u v := by
  simp [mul_ite, simplexWeights, hL.ne']

theorem sum_raw_weighted {L : ℝ} (hL : 0 < L) (a b : ℝ) (u : Vertex → ℝ) :
    (∑ c : Column, (triangleWeights a b c.1 * simplexWeights L u c.2) • rawPoint L c) =
      fun v => a * (shiftInt 1 v : ℝ) + b * (shiftInt 2 v : ℝ) + u v := by
  ext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hsum (t : Label) :
      (∑ o, triangleWeights a b t * simplexWeights L u o * rawPoint L (t, o) v) =
        triangleWeights a b t * (shiftInt t v : ℝ) + triangleWeights a b t * u v := by
    simp only [rawPoint, mul_assoc, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      simplexWeights_sum_mark hL, simplexWeights_sum, one_mul]
  simp only [hsum, Finset.sum_add_distrib, ← Finset.sum_mul,
    triangleWeights_sum, one_mul]
  rw [triangleWeights_sum_shift]

/-- The 39 listed points generate the entire bounded intersection. -/
theorem fullSet_eq_convexHull {L : ℝ} (hL : 0 < L) :
    FullSet L = convexHull ℝ (Set.range (fullPoint L)) := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with ⟨hg, hp, hs⟩
    obtain ⟨a, b, c, ha, hb, hab, hu⟩ := exists_nonneg_potential hp
    let u : Vertex → ℝ := fun v =>
      y v - a * (shiftInt 1 v : ℝ) - b * (shiftInt 2 v : ℝ) + c * (signInt v : ℝ)
    have su1 : ∑ v : Vertex, (shiftInt 1 v : ℝ) = 0 := by exact_mod_cast sum_shift_int 1
    have su2 : ∑ v : Vertex, (shiftInt 2 v : ℝ) = 0 := by exact_mod_cast sum_shift_int 2
    have sug : ∑ v : Vertex, (signInt v : ℝ) = 0 := by exact_mod_cast sum_sign_int
    have hus : ∑ v, u v ≤ L := by
      simpa only [u, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        su1, su2, sug, mul_zero, add_zero, sub_zero] using hs
    let w (p : Column) := triangleWeights a b p.1 * simplexWeights L u p.2
    have hw₁ (t : Label) : 0 ≤ triangleWeights a b t := by
      unfold triangleWeights
      split
      · linarith only [hab]
      · split <;> assumption
    have hw₂ (o : Option Vertex) : 0 ≤ simplexWeights L u o := by
      cases o with
      | none => exact sub_nonneg.mpr ((div_le_iff₀ hL).2 (by simpa using hus))
      | some v => exact div_nonneg (hu v) hL.le
    have hw : ∑ p, w p = 1 := by
      simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, simplexWeights_sum, mul_one,
        triangleWeights_sum]
    refine mem_convexHull_of_exists_fintype w (fullPoint L) (fun p => mul_nonneg (hw₁ _) (hw₂ _))
      hw (fun p => Set.mem_range_self p) ?_
    change (∑ p : Column, w p • gaugeLin (rawPoint L p)) = y
    simp only [← map_smul, ← map_sum, w, sum_raw_weighted hL]
    ext v
    change gauge (fun v => a * (shiftInt 1 v : ℝ) + b * (shiftInt 2 v : ℝ) + u v) v = y v
    simp only [gauge, shift_gauge, hg, sign_gauge, Int.cast_zero, Int.cast_neg, Int.cast_one, u]
    ring
  · exact convexHull_min (Set.range_subset_iff.mpr (fullPoint_mem hL.le)) (fullSet_convex L)

theorem fullSet_compact {L : ℝ} (hL : 0 < L) : IsCompact (FullSet L) := by
  rw [fullSet_eq_convexHull hL]
  exact (Set.finite_range (fullPoint L)).isCompact_convexHull ℝ

end NLA.NR02.LiuBase

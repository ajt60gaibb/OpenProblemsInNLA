import NLA.NR02.BaseHull
import NLA.NR02.BaseEntry

namespace NLA.NR02.LiuBase

open scoped BigOperators
open LiuGraph

def survivingTwin (o : Option Vertex) (j : Fin 6) : Bool :=
  if o = some (j, false) then true else false

theorem survivingTwin_ne (o : Option Vertex) (j : Fin 6) :
    o ≠ some (j, survivingTwin o j) := by
  unfold survivingTwin
  split <;> simp_all

private theorem rowPair_tight_of_mask (L : ℝ) (c : Column) (i j : Side)
    (h : i.1 = c.1 ∨ j.1 = c.1)
    (hi : c.2 ≠ some (evenNode i)) (hj : c.2 ≠ some (oddNode j)) :
    rowPair (i, j) (fullPoint L c) = 0 := by
  change rowPair (i, j) (gauge (rawPoint L c)) = 0
  rw [rowPair_gauge]
  have ht : gamma i.1 j.1 + shiftInt c.1 (evenNode i) + shiftInt c.1 (oddNode j) = 0 := by
    rcases i with ⟨i, b⟩
    rcases j with ⟨j, b'⟩
    rcases h with rfl | rfl
    · exact pair_tight_even c.1 j b b'
    · exact pair_tight_odd c.1 i b b'
  have he : (gamma i.1 j.1 : ℝ) + (shiftInt c.1 (evenNode i) : ℝ) +
      (shiftInt c.1 (oddNode j) : ℝ) = 0 := by exact_mod_cast ht
  simp only [rowPair, rawPoint, hi, hj, if_false, add_zero]
  linarith only [he]

/-- The tight pairs containing either center determine a signed potential on every surviving node. -/
theorem masked_tight_differences (L : ℝ) (c : Column) (x : Vertex → ℝ)
    (hx : ∀ a, rowPair a (fullPoint L c) = 0 → rowPair a x = 0) :
    ∃ k : ℝ, ∀ v, c.2 ≠ some v → x v - fullPoint L c v = k * (signInt v : ℝ) := by
  let i : Side := (c.1, survivingTwin c.2 (evenCluster c.1))
  let j : Side := (c.1, survivingTwin c.2 (evenCluster c.1 + 1))
  have hi : c.2 ≠ some (evenNode i) := survivingTwin_ne _ _
  have hj : c.2 ≠ some (oddNode j) := survivingTwin_ne _ _
  let y := fullPoint L c
  let dif v := x v - y v
  have hzero (p q : Side) (ht : p.1 = c.1 ∨ q.1 = c.1)
      (hp : c.2 ≠ some (evenNode p)) (hq : c.2 ≠ some (oddNode q)) :
      dif (evenNode p) + dif (oddNode q) = 0 := by
    have hY := rowPair_tight_of_mask L c p q ht hp hq
    have hX := hx (p, q) hY
    simp only [rowPair] at hY hX
    simp only [dif, y]
    linarith only [hY,hX]
  have hcenter := hzero i j (Or.inl rfl) hi hj
  refine ⟨dif (evenNode i), ?_⟩
  intro v hv
  rcases even_or_odd v with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have h := hzero s j (Or.inr rfl) hv hj
    change dif (evenNode s) = _
    rw [sign_even, Int.cast_one, mul_one]
    linarith only [h,hcenter]
  · have h := hzero i s (Or.inl rfl) hi hv
    change dif (oddNode s) = _
    rw [sign_odd, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
    linarith only [h]

/-- The gauge and, for a marked point, the tight sum determine the point uniquely. -/
theorem unique_from_tight (L : ℝ) (c : Column) (x : Vertex → ℝ)
    (hxg : x gaugeNode = 0)
    (hxpair : ∀ a, rowPair a (fullPoint L c) = 0 → rowPair a x = 0)
    (hxsum : (∑ v, fullPoint L c v) = L → (∑ v, x v) = L) :
    x = fullPoint L c := by
  obtain ⟨k, hk⟩ := masked_tight_differences L c x hxpair
  let d v := x v - fullPoint L c v
  have hg : d gaugeNode = 0 := by simp [d, hxg, fullPoint, gauge_at]
  have hs : ∑ v : Vertex, (signInt v : ℝ) = 0 := by exact_mod_cast sum_sign_int
  have hz : ∀ v, d v = k * (signInt v : ℝ) := by
    cases hc : c.2 with
    | none => exact fun v => hk v (by simp [hc])
    | some w =>
      let err := d w - k * (signInt w : ℝ)
      have hd (v : Vertex) : d v = k * (signInt v : ℝ) + (if v = w then err else 0) := by
        by_cases h : v = w
        · subst v
          simp [err]
        · have ht := hk v (by simpa [hc, eq_comm] using h)
          simpa [h] using ht
      have hpoint : ∑ v, fullPoint L c v = L := by
        change ∑ v, gauge (rawPoint L c) v = L
        rw [sum_gauge, sum_rawPoint, hc]
        rfl
      have hsum : ∑ v, d v = 0 := by
        have hxs := hxsum hpoint
        simp only [d, Finset.sum_sub_distrib, hpoint, hxs, sub_self]
      have herr : err = 0 := by
        simpa only [hd, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add] using hsum
      intro v
      rw [hd, herr]
      simp
  have hk0 : k = 0 := by
    have h := hz gaugeNode
    simpa [hg, sign_gauge] using h.symm
  funext v
  have hv := hz v
  simpa [d, hk0, sub_eq_zero] using hv

private theorem rowPair_combo (q : Pair) (x y : Vertex → ℝ) {a b : ℝ} (hab : a+b=1) :
    rowPair q (a • x + b • y) = a * rowPair q x + b * rowPair q y := by
  simp only [rowPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith only [congrArg (fun c : ℝ => c * (gamma q.1.1 q.2.1 : ℝ)) hab]

theorem fullPoint_extreme {L : ℝ} (hL : 0 < L) (c : Column) :
    fullPoint L c ∈ (FullSet L).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨fullPoint_mem hL.le c, ?_⟩
  rintro x ⟨hxg, hxp, hxs⟩ y ⟨hyg, hyp, hys⟩ ⟨a, b, ha, hb, hab, he⟩
  apply unique_from_tight L c x hxg
  · intro q hq
    have hc := rowPair_combo q x y hab
    rw [he, hq] at hc
    have hnon := mul_nonneg hb.le (hyp q)
    by_contra! hpos
    have hstrict := mul_pos ha (lt_of_le_of_ne (hxp q) (Ne.symm hpos))
    linarith only [hc, hnon, hstrict]
  · intro h
    have hsum := congrArg (fun z : Vertex → ℝ => ∑ v, z v) he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [h] at hsum
    by_contra hn
    have ht := mul_lt_mul_of_pos_left (lt_of_le_of_ne hxs hn) ha
    have hs := mul_le_mul_of_nonneg_left hys hb.le
    nlinarith only [ht, hs, hsum, congrArg (fun c : ℝ => c * L) hab]

theorem fullSet_extremePoints {L : ℝ} (hL : 0 < L) :
    (FullSet L).extremePoints ℝ = Set.range (fullPoint L) := by
  apply Set.Subset.antisymm
  · rw [fullSet_eq_convexHull hL]
    exact extremePoints_convexHull_subset
  · exact Set.range_subset_iff.mpr (fullPoint_extreme hL)

end NLA.NR02.LiuBase

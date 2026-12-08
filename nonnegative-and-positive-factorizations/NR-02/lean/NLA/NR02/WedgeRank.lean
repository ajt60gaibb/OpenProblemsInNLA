import NLA.NR02.Rank
import Mathlib.Data.Matrix.Block

namespace NLA.NR02

open scoped BigOperators

variable {ι κ : Type*} [Fintype κ]

/-- Duplicate each column and append the two endpoint slacks for a wedge. -/
def wedgeMatrix (X : Matrix ι κ ℝ) (σ : κ → ℝ) : Matrix (ι ⊕ Bool) (κ × Bool) ℝ :=
  fun i c ↦ Sum.elim (fun j ↦ X j c.1) (fun t ↦ if t = c.2 then σ c.1 else 0) i

private theorem wedgeRank_le {X : Matrix ι κ ℝ} {σ : κ → ℝ}
    (hX : ∀ i c, 0 ≤ X i c) (hσ : ∀ c, 0 ≤ σ c) :
    nonnegativeRank (wedgeMatrix X σ) ≤ nonnegativeRank X + 2 := by
  let r := nonnegativeRank X
  obtain ⟨W, H, hW, hH, eq⟩ := hasNonnegativeFactorization_rank hX
  let W' : Matrix (ι ⊕ Bool) (Fin r ⊕ Bool) ℝ :=
    fun i g ↦ match i, g with
      | .inl j, .inl a => W j a
      | .inr t, .inr s => if t = s then 1 else 0
      | _, _ => 0
  let H' : Matrix (Fin r ⊕ Bool) (κ × Bool) ℝ :=
    fun g c ↦ Sum.elim (fun a ↦ H a c.1) (fun s ↦ if s = c.2 then σ c.1 else 0) g
  have hW' : ∀ i a, 0 ≤ W' i a := by
    rintro (i | t) (a | s)
    all_goals simp [W', hW, apply_ite (fun x : ℝ ↦ 0 ≤ x)]
  have hH' : ∀ a c, 0 ≤ H' a c := by
    rintro (a | s) c
    all_goals simp [H', hH, hσ, apply_ite (fun x : ℝ ↦ 0 ≤ x)]
  have hentry i c : X i c = ∑ a : Fin r, W i a * H a c :=
    congrFun (congrFun eq i) c
  have hprod : ∀ i c, wedgeMatrix X σ i c = ∑ a, W' i a * H' a c := by
    rintro (i | t) ⟨c, s⟩
    · simpa [wedgeMatrix, W', H', Fintype.sum_sum_type] using hentry i c
    · cases t <;> cases s <;>
        simp [wedgeMatrix, W', H', Fintype.sum_sum_type]
  simpa [r] using nonnegativeRank_le_card W' H' hW' hH' hprod

/-- Liu's wedge rank formula when each old row has a zero at a column with positive new slack.
This is the case needed when the old rows are distinct facets of a polytope. -/
theorem nonnegativeRank_wedgeMatrix {X : Matrix ι κ ℝ} {σ : κ → ℝ}
    (hX : ∀ i c, 0 ≤ X i c) (hσ : ∀ c, 0 ≤ σ c)
    (hpos : ∃ c, 0 < σ c) (hwitness : ∀ i, ∃ c, X i c = 0 ∧ 0 < σ c) :
    nonnegativeRank (wedgeMatrix X σ) = nonnegativeRank X + 2 := by
  classical
  apply le_antisymm (wedgeRank_le hX hσ)
  by_contra! hlt
  have hY : ∀ i c, 0 ≤ wedgeMatrix X σ i c := by
    rintro (i | t) c
    all_goals simp [wedgeMatrix, hX, hσ, apply_ite (fun x : ℝ ↦ 0 ≤ x)]
  set r := nonnegativeRank (wedgeMatrix X σ)
  obtain ⟨W, H, hW, hH, eq⟩ := hasNonnegativeFactorization_rank hY
  have hentry i c : wedgeMatrix X σ i c = ∑ a : Fin r, W i a * H a c :=
    congrFun (congrFun eq i) c
  have hzero {i c} (hz : wedgeMatrix X σ i c = 0) (a : Fin r) : W i a * H a c = 0 := by
    have hsum : ∑ a : Fin r, W i a * H a c = 0 := (hentry i c).symm.trans hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_nonneg (hW i a) (hH a c))).mp
      hsum a (Finset.mem_univ a)
  let active : Bool → Finset (Fin r) := fun t ↦ Finset.univ.filter
    (fun a ↦ 0 < W (Sum.inr t) a ∧ ∃ c, 0 < H a c)
  have hmem (t a) : a ∈ active t ↔ 0 < W (Sum.inr t) a ∧ ∃ c, 0 < H a c := by
    simp [active]
  have haway {t a} (ha : a ∈ active t) (c : κ) : H a (c, !t) = 0 := by
    have h := hzero (i := Sum.inr t) (c := (c, !t)) (by cases t <;> simp [wedgeMatrix]) a
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt ((hmem t a).mp ha).1)
  have hhit (t : Bool) (c : κ) (hc : 0 < σ c) : ∃ a ∈ active t, 0 < H a (c, t) := by
    have hsum : ∑ a : Fin r, W (Sum.inr t) a * H a (c, t) = σ c := by
      simpa [wedgeMatrix] using (hentry (Sum.inr t) (c, t)).symm
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ ne_of_gt hc)
    have hp : 0 < W (Sum.inr t) a * H a (c, t) :=
      lt_of_le_of_ne (mul_nonneg (hW _ _) (hH _ _)) (Ne.symm ha)
    have hWa : 0 < W (Sum.inr t) a := pos_of_mul_pos_left hp (hH _ _)
    have hHa : 0 < H a (c, t) := pos_of_mul_pos_right hp (hW _ _)
    exact ⟨a, (hmem t a).mpr ⟨hWa, (c, t), hHa⟩, hHa⟩
  have hcard_le (t : Bool) : nonnegativeRank X ≤ r - (active t).card := by
    have h := nonnegativeRank_le_card_of_support (X := X)
      (fun i a ↦ W (Sum.inl i) a) (fun a c ↦ H a (c, !t)) (active t)ᶜ
      (fun i a ↦ hW (Sum.inl i) a) (fun a c ↦ hH a (c, !t))
      (fun i c ↦ hentry (Sum.inl i) (c, !t)) (fun a ha i c ↦ by
        have ha' : a ∈ active t := by simpa using ha
        simp [haway ha' c])
    simpa [Finset.card_compl] using h
  have hcard (t : Bool) : (active t).card = 1 := by
    obtain ⟨c, hc⟩ := hpos
    obtain ⟨a, ha, _⟩ := hhit t c hc
    have hpositive := Finset.card_pos.mpr ⟨a, ha⟩
    have hle := hcard_le t
    have hbound : (active t).card ≤ r := by simpa using Finset.card_le_univ (active t)
    omega
  have hdisjoint : Disjoint (active false) (active true) := by
    refine Finset.disjoint_left.mpr fun a hfalse htrue ↦ ?_
    obtain ⟨⟨c, t⟩, hc⟩ := ((hmem false a).mp hfalse).2
    cases t
    · exact hc.ne' (haway htrue c)
    · exact hc.ne' (haway hfalse c)
  have hvanish {t a} (ha : a ∈ active t) (i : ι) : W (Sum.inl i) a = 0 := by
    obtain ⟨c, hc, hs⟩ := hwitness i
    obtain ⟨b, hb, hHb⟩ := hhit t c hs
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (hcard t)
    have hab : a = b := by
      rw [hg, Finset.mem_singleton] at ha hb
      exact ha.trans hb.symm
    subst b
    exact (mul_eq_zero.mp (hzero (i := Sum.inl i) (c := (c, t)) hc a)).resolve_right
      (ne_of_gt hHb)
  have h := nonnegativeRank_le_card_of_support (X := X)
    (fun i a ↦ W (Sum.inl i) a) (fun a c ↦ H a (c, false))
    (active false ∪ active true)ᶜ (fun i a ↦ hW (Sum.inl i) a) (fun a c ↦ hH a (c, false))
    (fun i c ↦ hentry (Sum.inl i) (c, false)) (fun a ha i c ↦ by
      have ha' : a ∈ active false ∪ active true := by
        by_contra hnot
        exact ha (Finset.mem_compl.mpr hnot)
      rcases Finset.mem_union.mp ha' with hf | ht
      · simp [hvanish hf i]
      · simp [hvanish ht i])
  have hsum : (active false ∪ active true).card = 2 := by
    rw [Finset.card_union_of_disjoint hdisjoint, hcard, hcard]
  have hbound : (active false ∪ active true).card ≤ r := by
    simpa using Finset.card_le_univ (active false ∪ active true)
  simp only [Finset.card_compl, hsum, Fintype.card_fin] at h
  omega

end NLA.NR02

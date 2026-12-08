import NLA.NR02.GraphObstruction
import NLA.NR02.GraphLimit

namespace NLA.NR02.LiuGraph

section FactorSupport

variable {B : Type*} [Fintype B] [DecidableEq B] {r : ℕ}
variable {W : Matrix (B × Edge) (Fin r) ℝ} {H : Matrix (Fin r) (LimitColumn B) ℝ}

private noncomputable def unusedExtras (p : B × Vertex → Fin r) : Finset (Fin r) := by
  classical
  exact (extraGenerators p).filter (fun a ↦ (∀ v, ¬ IsActiveAt W H a v) ∧ ∃ e, 0 < W e a)

omit [Fintype B] in
private theorem window_coefficient_zero_of_missing
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {a b e t} (hp : 0 < W (b, e) a) (hz : windowBit (t b) e = 0) : H a (Sum.inl t) = 0 := by
  have hz' : (blockLimitMatrix : Matrix (B × Edge) (LimitColumn B) ℝ) (b, e) (Sum.inl t) = 0 := by
    simp [blockLimitMatrix, hz]
  exact (mul_eq_zero.mp (zero_term_of_sum_zero hW hH hX hz' a)).resolve_left (ne_of_gt hp)

private theorem exists_unusedExtra_for_window [Nonempty B]
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {p : B × Vertex → Fin r} (hp : ∀ v, IsPrivateFor W H (p v) v)
    (hb : (extraGenerators p).card ≤ Fintype.card B) (t : B → Label) :
    ∃ a ∈ unusedExtras (W := W) (H := H) p, 0 < H a (Sum.inl t) := by
  classical
  obtain ⟨a, ha, hn, hc, hw⟩ := window_uses_unassigned_extra hW hH hX hp hb t
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, hn, hw⟩, hc⟩

private theorem two_le_card_unusedExtras [Nonempty B]
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {p : B × Vertex → Fin r} (hp : ∀ v, IsPrivateFor W H (p v) v)
    (hb : (extraGenerators p).card ≤ Fintype.card B) : 2 ≤ (unusedExtras (W := W) (H := H) p).card := by
  classical
  obtain ⟨a, ha, _⟩ := exists_unusedExtra_for_window hW hH hX hp hb (fun _ ↦ 0)
  obtain ⟨⟨b, e⟩, hpos⟩ := (Finset.mem_filter.mp ha).2.2
  obtain ⟨t, ht⟩ := window_has_zero e
  obtain ⟨c, hc, hcoef⟩ := exists_unusedExtra_for_window hW hH hX hp hb (fun _ ↦ t)
  have hne : c ≠ a := by
    intro he
    subst c
    exact (ne_of_gt hcoef) (window_coefficient_zero_of_missing hW hH hX hpos (t := fun _ ↦ t) ht)
  by_contra! hlt
  exact hne (Finset.card_le_one.mp (by omega) _ hc _ ha)

end FactorSupport

private theorem soloBlock_no_factor :
    ¬ HasNonnegativeFactorization (blockLimitMatrix (B := Unit)) 13 := by
  classical
  intro h
  obtain ⟨W, H, hW, hH, hX⟩ := h
  have hr : 13 ≤ Fintype.card (Unit × Vertex) + 2 := by simp [Vertex]
  choose p hp using exists_private_generators hW hH hX hr
  have hsize := extraGenerators_card hp
  have hb : (extraGenerators p).card ≤ Fintype.card Unit := by
    simp [Vertex] at hsize ⊢
    omega
  have hh := two_le_card_unusedExtras hW hH hX hp hb
  have hsub : (unusedExtras (W := W) (H := H) p).card ≤ (extraGenerators p).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simp only [Fintype.card_unit] at hb
  omega

set_option maxHeartbeats 2000000 in
private theorem pairBlock_no_factor :
    ¬ HasNonnegativeFactorization (blockLimitMatrix (B := Bool)) 26 := by
  classical
  intro h
  obtain ⟨W, H, hW, hH, hX⟩ := h
  have hr : 26 ≤ Fintype.card (Bool × Vertex) + 2 := by simp [Vertex]
  choose p hp using exists_private_generators hW hH hX hr
  have hsize : (extraGenerators p).card = 2 := by
    have hh := extraGenerators_card hp
    simp [Vertex] at hh
    omega
  have hbound : (extraGenerators p).card ≤ Fintype.card Bool := by simp [hsize]
  have hcard := two_le_card_unusedExtras hW hH hX hp hbound
  have hsub : unusedExtras (W := W) (H := H) p ⊆ extraGenerators p := Finset.filter_subset _ _
  have heq : unusedExtras (W := W) (H := H) p = extraGenerators p :=
    Finset.eq_of_subset_of_card_le hsub (by simpa only [hsize] using hcard)
  have hnone a (ha : a ∈ extraGenerators p) : ∀ v, ¬ IsActiveAt W H a v :=
    (Finset.mem_filter.mp (heq.symm ▸ ha)).2.1
  have hspread a (ha : a ∈ extraGenerators p) : ∃ t : Bool → Label, H a (Sum.inl t) = 0 := by
    obtain ⟨⟨u, e⟩, hp⟩ := (Finset.mem_filter.mp (heq.symm ▸ ha)).2.2
    obtain ⟨s, hs⟩ := window_has_zero e
    exact ⟨fun _ ↦ s, window_coefficient_zero_of_missing hW hH hX hp hs⟩
  obtain ⟨g, h, hgh, hgheq⟩ := Finset.card_eq_two.mp hsize
  have hall (b : Bool) {a a' : Fin 26} (ha : a ∈ extraGenerators p)
      (hpair : ∀ c ∈ extraGenerators p, c = a ∨ c = a') : ∃ e, 0 < W (b, e) a' := by
    obtain ⟨t, ht⟩ := hspread a ha
    obtain ⟨g', hg', _, hcoef, hpos⟩ := window_uses_extra_on_block hW hH hX hp
      (b := b) (f := fun _ ↦ false) (fun a ha v hv ↦ False.elim (hnone a ha (b, v) hv)) t
    rcases hpair g' hg' with h | h
    · subst g'
      exact False.elim ((ne_of_gt hcoef) ht)
    · simpa only [h] using hpos
  have hgmem : g ∈ extraGenerators p := by simp [hgheq]
  have hhmem : h ∈ extraGenerators p := by simp [hgheq]
  obtain ⟨e₀, he₀⟩ := hall false hhmem (a' := g) (fun c hc ↦ by
    simpa [hgheq, or_comm] using hc)
  obtain ⟨e₁, he₁⟩ := hall true hgmem (a' := h) (fun c hc ↦ by
    simpa [hgheq] using hc)
  obtain ⟨s₀, hs₀⟩ := window_has_zero e₀
  obtain ⟨s₁, hs₁⟩ := window_has_zero e₁
  let t : Bool → Label := fun b ↦ if b then s₁ else s₀
  have hz₀ : H g (Sum.inl t) = 0 := window_coefficient_zero_of_missing hW hH hX (t := t) he₀ hs₀
  have hz₁ : H h (Sum.inl t) = 0 := window_coefficient_zero_of_missing hW hH hX (t := t) he₁ hs₁
  obtain ⟨a, ha, hcoef⟩ := exists_unusedExtra_for_window hW hH hX hp hbound t
  have ha' : a = g ∨ a = h := by
    have hm := hsub ha
    simpa [hgheq] using hm
  rcases ha' with rfl | rfl
  · exact (ne_of_gt hcoef) hz₀
  · exact (ne_of_gt hcoef) hz₁

private theorem blockLimit_star_entry {B : Type*} [DecidableEq B] (e : B × Edge) (v : B × Vertex) :
    (blockLimitMatrix : Matrix (B × Edge) (LimitColumn B) ℝ) e (Sum.inr v) =
      if e.1 = v.1 then (starBit v.2 e.2 : ℝ) else 0 := by
  change (if e ∈ blockIncident v then (1 : ℝ) else 0) = _
  have hmem : e ∈ blockIncident v ↔ e.1 = v.1 ∧ starBit v.2 e.2 = 1 := by
    simp only [blockIncident, Finset.mem_product, Finset.mem_singleton, incidentEdges,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [if_congr hmem rfl rfl]
  by_cases h : e.1 = v.1 <;> simp [h]
  unfold starBit
  split <;> norm_num

theorem soloLimit_no_factor : ¬ HasNonnegativeFactorization (soloLimitFamily 0) 13 := by
  intro h
  let sel : LimitColumn Unit → Label ⊕ Vertex :=
    Sum.elim (fun t ↦ .inl (t ())) (fun v ↦ .inr v.2)
  apply soloBlock_no_factor
  have heq : (blockLimitMatrix (B := Unit)) = fun e c ↦ soloLimitFamily 0 e.2 (sel c) := by
    ext e c
    rcases c with t | v
    · exact rfl
    · rw [blockLimit_star_entry]
      simp [sel, soloLimitFamily]
  rw [heq]
  simpa only [mul_one] using h.submatrix_mul_columns Prod.snd sel (fun _ ↦ 1) (fun _ ↦ zero_le_one)

theorem pairLimit_no_factor : ¬ HasNonnegativeFactorization (pairLimitFamily 0) 26 := by
  intro h
  let row (e : Bool × Edge) : Edge ⊕ Edge := if e.1 then .inr e.2 else .inl e.2
  let sel : LimitColumn Bool → (Label × Label) ⊕ (Vertex ⊕ Vertex) :=
    Sum.elim (fun t ↦ .inl (t false, t true)) (fun v ↦ .inr (if v.1 then .inr v.2 else .inl v.2))
  apply pairBlock_no_factor
  have heq : (blockLimitMatrix (B := Bool)) = fun e c ↦ pairLimitFamily 0 (row e) (sel c) := by
    ext e c
    rcases e with ⟨b, e⟩
    rcases c with t | ⟨u, v⟩
    · cases b <;> rfl
    · rw [blockLimit_star_entry]
      cases b <;> cases u <;> simp [row, sel, pairLimitFamily]
  rw [heq]
  simpa only [mul_one] using h.submatrix_mul_columns row sel (fun _ ↦ 1) (fun _ ↦ zero_le_one)

/-- Liu's exact selected-row nonnegative rank gap at an arbitrarily large parameter. -/
theorem exists_exact_ranks (bound : ℝ) :
    ∃ L : ℝ, bound < L ∧ 0 < L ∧ nonnegativeRank (matrix L) = 14 ∧
      nonnegativeRank (stack (matrix L) (matrix L)) = 27 :=
  exists_exact_ranks_of_limit soloLimit_no_factor pairLimit_no_factor bound

end NLA.NR02.LiuGraph

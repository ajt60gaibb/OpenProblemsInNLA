import NLA.NR02.GraphCycle

namespace NLA.NR02.LiuGraph

open scoped BigOperators

variable {B : Type*} [Fintype B] [DecidableEq B] {r : ℕ}
variable {W : Matrix (B × Edge) (Fin r) ℝ} {H : Matrix (Fin r) (LimitColumn B) ℝ}

def extraGenerators (p : B × Vertex → Fin r) : Finset (Fin r) := (Finset.univ.image p)ᶜ

omit [Fintype B] [DecidableEq B] in
theorem privateGenerators_injective {p : B × Vertex → Fin r}
    (hp : ∀ v, IsPrivateFor W H (p v) v) : Function.Injective p := by
  intro v w he
  exact (hp w).2 v (he ▸ (hp v).1)

omit [DecidableEq B] in
theorem extraGenerators_card {p : B × Vertex → Fin r} (hp : ∀ v, IsPrivateFor W H (p v) v) :
    (extraGenerators p).card + Fintype.card (B × Vertex) = r := by
  have h := Finset.card_compl_add_card (Finset.univ.image p)
  rw [Finset.card_image_of_injective _ (privateGenerators_injective hp)] at h
  simpa [extraGenerators] using h

omit [DecidableEq B] in
theorem active_is_reserved_or_extra {p : B × Vertex → Fin r}
    (hp : ∀ v, IsPrivateFor W H (p v) v) {a v} (ha : IsActiveAt W H a v) :
    a = p v ∨ a ∈ extraGenerators p := by
  by_cases he : a ∈ extraGenerators p
  · exact Or.inr he
  · have he' : a ∈ Finset.univ.image p := by
      by_contra hn
      exact he (Finset.mem_compl.mpr hn)
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he'
    exact Or.inl (congrArg p ((hp w).2 v ha).symm)

omit [Fintype B] [DecidableEq B] in
private theorem product_zero_of_inactive
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c)
    {a v} (ha : ¬ IsActiveAt W H a v) (e) : W e a * H a (Sum.inr v) = 0 := by
  by_contra hz
  have hp := lt_of_le_of_ne (mul_nonneg (hW e a) (hH a (Sum.inr v))) (Ne.symm hz)
  exact ha ⟨⟨e, pos_of_mul_pos_left hp (hH _ _)⟩, pos_of_mul_pos_right hp (hW _ _)⟩

private theorem cycleAlt_reserved_of_no_extra
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {p : B × Vertex → Fin r} (hp : ∀ v, IsPrivateFor W H (p v) v)
    {v} (hn : ∀ a ∈ extraGenerators p, ¬ IsActiveAt W H a v) (b : B) (f : Fin 6 → Bool) :
    cycleAlt b f (fun e ↦ W e (p v)) = 0 := by
  have he : (fun e ↦ blockLimitMatrix e (Sum.inr v)) =
      H (p v) (Sum.inr v) • (fun e ↦ W e (p v)) := by
    rw [column_expansion hX]
    apply Finset.sum_eq_single (p v)
    · intro a _ ha
      funext e
      have hin : ¬ IsActiveAt W H a v := by
        intro hf
        exact (active_is_reserved_or_extra hp hf).elim ha (fun hm ↦ hn a hm hf)
      simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using product_zero_of_inactive hW hH hin e
    · simp
  have hz := cycleAlt_star b f v
  rw [he, map_smul, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (hp v).1.2)

private noncomputable def assignedExtras (p : B × Vertex → Fin r) (b : B) : Finset (Fin r) := by
  classical
  exact (extraGenerators p).filter (fun a ↦ ∃ v : Vertex, IsActiveAt W H a (b, v))

private theorem exists_block_with_one_extra [Nonempty B]
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {p : B × Vertex → Fin r} (hb : (extraGenerators p).card ≤ Fintype.card B) :
    ∃ b, (assignedExtras (W := W) (H := H) p b).card ≤ 1 := by
  classical
  let A := assignedExtras (W := W) (H := H) p
  have hd : ((Finset.univ : Finset B) : Set B).PairwiseDisjoint A := by
    intro b _ c _ hne
    refine Finset.disjoint_left.mpr fun a hb hc ↦ ?_
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hc).2
    exact hne (hv.same_block hW hH hX hw)
  have hsub : Finset.univ.biUnion A ⊆ extraGenerators p := by
    intro a ha
    obtain ⟨b, _, he⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp he).1
  by_contra! he
  have hl : Fintype.card B * 2 ≤ ∑ b, (A b).card := by
    have hsum : (∑ _b : B, 2) ≤ ∑ b, (A b).card :=
      Finset.sum_le_sum fun b _ ↦ Nat.succ_le_of_lt (he b)
    simpa using hsum
  rw [← Finset.card_biUnion hd] at hl
  have hcard : 0 < Fintype.card B := Fintype.card_pos
  have := hl.trans ((Finset.card_le_card hsub).trans hb)
  omega

private theorem exists_cycle_avoiding_extras
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {p : B × Vertex → Fin r} {b : B} (hcard : (assignedExtras (W := W) (H := H) p b).card ≤ 1) :
    ∃ f : Fin 6 → Bool, ∀ a ∈ extraGenerators p, ∀ v : Vertex,
      IsActiveAt W H a (b, v) → f v.1 ≠ v.2 := by
  classical
  let A := assignedExtras (W := W) (H := H) p b
  by_cases he : A.Nonempty
  · obtain ⟨a, ha⟩ := he
    obtain ⟨f, hf⟩ := exists_cycle_avoiding_active hW hH hX (Finset.mem_filter.mp ha).2
    refine ⟨f, fun c hc v hv ↦ ?_⟩
    have hca : c = a := Finset.card_le_one.mp hcard _ (Finset.mem_filter.mpr ⟨hc, v, hv⟩) _ ha
    exact hf v (hca ▸ hv)
  · refine ⟨fun _ ↦ false, fun a ha v hv ↦ False.elim ?_⟩
    exact he ⟨a, Finset.mem_filter.mpr ⟨ha, v, hv⟩⟩

private theorem cycleAlt_zero_of_assigned
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {p : B × Vertex → Fin r} (hp : ∀ v, IsPrivateFor W H (p v) v)
    {b : B} {f : Fin 6 → Bool}
    (hf : ∀ a ∈ extraGenerators p, ∀ v : Vertex, IsActiveAt W H a (b, v) → f v.1 ≠ v.2)
    {a v} (ha : IsActiveAt W H a v) : cycleAlt b f (fun e ↦ W e a) = 0 := by
  classical
  by_cases hblock : v.1 = b
  · rcases v with ⟨c, v⟩
    change c = b at hblock
    subst c
    by_cases hx : ∃ a' ∈ extraGenerators p, IsActiveAt W H a' (b, v)
    · obtain ⟨a', ha', hv⟩ := hx
      exact cycleAlt_generator_eq_zero_of_away hW hH hX ha (Or.inr (hf a' ha' v hv))
    · have hn (g) (hg : g ∈ extraGenerators p) : ¬ IsActiveAt W H g (b, v) :=
        fun he ↦ hx ⟨g, hg, he⟩
      have heq : a = p (b, v) :=
        (active_is_reserved_or_extra hp ha).resolve_right (fun hm ↦ hn a hm ha)
      subst a
      exact cycleAlt_reserved_of_no_extra hW hH hX hp hn b f
  · exact cycleAlt_generator_eq_zero_of_away hW hH hX ha (Or.inl hblock)

theorem window_uses_extra_on_block
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {p : B × Vertex → Fin r} (hp : ∀ v, IsPrivateFor W H (p v) v)
    {b : B} {f : Fin 6 → Bool}
    (hf : ∀ a ∈ extraGenerators p, ∀ v : Vertex, IsActiveAt W H a (b, v) → f v.1 ≠ v.2)
    (t : B → Label) : ∃ a ∈ extraGenerators p, (∀ v, ¬ IsActiveAt W H a v) ∧
      0 < H a (Sum.inl t) ∧ ∃ e : Edge, 0 < W (b, e) a := by
  classical
  have heq := cycleAlt_window b f t
  rw [column_expansion hX, map_sum] at heq
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (heq ▸ one_ne_zero)
  rw [map_smul, smul_eq_mul, mul_ne_zero_iff] at ha
  have hnone v : ¬ IsActiveAt W H a v := fun hv ↦
    ha.2 (cycleAlt_zero_of_assigned hW hH hX hp hf hv)
  have hpos : ∃ e : Edge, 0 < W (b, e) a := by
    by_contra! hz
    have hz' e : W (b, e) a = 0 := le_antisymm (hz e) (hW _ _)
    apply ha.2
    simp [cycleAlt, hz']
  have hx : a ∈ extraGenerators p := by
    by_contra hnot
    have hm : a ∈ Finset.univ.image p := by
      by_contra hn
      exact hnot (Finset.mem_compl.mpr hn)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hm
    exact hnone v (hp v).1
  exact ⟨a, hx, hnone, lt_of_le_of_ne (hH _ _) (Ne.symm ha.1), hpos⟩

theorem window_uses_unassigned_extra [Nonempty B]
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {p : B × Vertex → Fin r} (hp : ∀ v, IsPrivateFor W H (p v) v)
    (hb : (extraGenerators p).card ≤ Fintype.card B) (t : B → Label) :
    ∃ a ∈ extraGenerators p, (∀ v, ¬ IsActiveAt W H a v) ∧
      0 < H a (Sum.inl t) ∧ ∃ e, 0 < W e a := by
  obtain ⟨b, hb⟩ := exists_block_with_one_extra hW hH hX hb
  obtain ⟨f, hf⟩ := exists_cycle_avoiding_extras hW hH hX hb
  obtain ⟨a, ha, hn, hpos, ⟨e, he⟩⟩ := window_uses_extra_on_block hW hH hX hp hf t
  exact ⟨a, ha, hn, hpos, (b, e), he⟩

end NLA.NR02.LiuGraph

import NLA.NR02.GraphIncidence

namespace NLA.NR02.LiuGraph

open scoped BigOperators

variable {B : Type*} [DecidableEq B]

abbrev LimitColumn (B : Type*) := (B → Label) ⊕ (B × Vertex)

/-- The limit matrix on any finite number of disjoint blocks. -/
def blockLimitMatrix : Matrix (B × Edge) (LimitColumn B) ℝ :=
  fun e c ↦ Sum.elim (fun t ↦ windowBit (t e.1) e.2)
    (fun v ↦ if e ∈ blockIncident v then 1 else 0) c

variable {r : ℕ}
variable (W : Matrix (B × Edge) (Fin r) ℝ) (H : Matrix (Fin r) (LimitColumn B) ℝ)

/-- A generator is active at a vertex when it is nonzero and contributes to that star. -/
def IsActiveAt (a : Fin r) (v : B × Vertex) : Prop :=
  (∃ e, 0 < W e a) ∧ 0 < H a (Sum.inr v)

def IsPrivateFor (a : Fin r) (v : B × Vertex) : Prop :=
  IsActiveAt W H a v ∧ ∀ w, IsActiveAt W H a w → w = v

variable {W H}

omit [DecidableEq B] in
theorem positive_term_of_sum_pos {X : Matrix (B × Edge) (LimitColumn B) ℝ}
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : X = W * H)
    {e c} (hpos : 0 < X e c) : ∃ a, 0 < W e a ∧ 0 < H a c := by
  have heq : X e c = ∑ a, W e a * H a c := congrFun (congrFun hX e) c
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (heq ▸ ne_of_gt hpos)
  have hpos' := lt_of_le_of_ne (mul_nonneg (hW e a) (hH a c)) (Ne.symm ha)
  exact ⟨a, pos_of_mul_pos_left hpos' (hH a c), pos_of_mul_pos_right hpos' (hW e a)⟩

omit [DecidableEq B] in
theorem zero_term_of_sum_zero {X : Matrix (B × Edge) (LimitColumn B) ℝ}
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : X = W * H)
    {e c} (hz : X e c = 0) (a : Fin r) : W e a * H a c = 0 := by
  have heq : X e c = ∑ a, W e a * H a c := congrFun (congrFun hX e) c
  rw [heq] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_nonneg (hW e a) (hH a c))).mp
    hz a (Finset.mem_univ a)

theorem IsActiveAt.mem_blockIncident_of_pos
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c)
    (hX : blockLimitMatrix = W * H) {a v} (ha : IsActiveAt W H a v)
    {e} (he : 0 < W e a) : e ∈ blockIncident v := by
  by_contra hn
  have heq : (blockLimitMatrix : Matrix (B × Edge) (LimitColumn B) ℝ) e (Sum.inr v) = 0 := by
    simp [blockLimitMatrix, hn]
  exact (mul_pos he ha.2).ne' (zero_term_of_sum_zero hW hH hX heq a)

/-- A factorization of the limit matrix with at most two more generators than
vertices assigns a private generator to every vertex. -/
theorem exists_private_generators [Fintype B]
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c)
    (hX : blockLimitMatrix = W * H) (hr : r ≤ Fintype.card (B × Vertex) + 2) :
    ∀ v, ∃ a, IsPrivateFor W H a v := by
  classical
  let good : Finset (B × Vertex) := Finset.univ.filter (fun v ↦ ∃ a, IsPrivateFor W H a v)
  let bad := goodᶜ
  let reserved : Finset (Fin r) := Finset.univ.filter (fun a ↦ ∃ v, IsPrivateFor W H a v)
  let free := reservedᶜ
  let badEdges := bad.biUnion blockIncident
  have hgood (v) : v ∈ good ↔ ∃ a, IsPrivateFor W H a v := by simp [good]
  have hbad (v) : v ∈ bad ↔ ¬ ∃ a, IsPrivateFor W H a v := by simp [bad, hgood]
  have hres a : a ∈ reserved ↔ ∃ v, IsPrivateFor W H a v := by simp [reserved]
  have hfree a : a ∈ free ↔ ¬ ∃ v, IsPrivateFor W H a v := by simp [free, hres]
  have hgood_le : good.card ≤ reserved.card := by
    have hchoose (v : good) : ∃ a, IsPrivateFor W H a v := (hgood v).mp v.property
    choose a ha using hchoose
    let f : good → reserved := fun v ↦ ⟨a v, (hres _).mpr ⟨v, ha v⟩⟩
    have hf : Function.Injective f := by
      intro v w he
      have heq : a v = a w := congrArg Subtype.val he
      apply Subtype.ext
      exact (ha w).2 v (heq ▸ (ha v).1)
    simpa using Fintype.card_le_of_injective f hf
  have hbadEdges_le : badEdges.card ≤ free.card := by
    have hchoose (e : badEdges) : ∃ a ∈ free, 0 < W e a ∧
        ∃ v w, v ≠ w ∧ IsActiveAt W H a v ∧ IsActiveAt W H a w := by
      obtain ⟨v, hv, he⟩ := Finset.mem_biUnion.mp e.property
      have hentry : (blockLimitMatrix : Matrix (B × Edge) (LimitColumn B) ℝ)
          e (Sum.inr v) = 1 := by simp [blockLimitMatrix, he]
      obtain ⟨a, hWa, hHa⟩ := positive_term_of_sum_pos hW hH hX (hentry ▸ zero_lt_one)
      have hactive : IsActiveAt W H a v := ⟨⟨e, hWa⟩, hHa⟩
      have hn := (hbad _).mp hv
      have hnp : ¬ IsPrivateFor W H a v := fun h ↦ hn ⟨a, h⟩
      have hother : ∃ w, v ≠ w ∧ IsActiveAt W H a w := by
        by_contra! h
        refine hnp ⟨hactive, fun w hw ↦ ?_⟩
        by_contra hne
        exact h w (Ne.symm hne) hw
      have ha : a ∈ free := by
        refine (hfree _).mpr fun ⟨w, hw⟩ ↦ ?_
        have heq := hw.2 v hactive
        subst v
        exact hnp hw
      obtain ⟨w, hne, hw⟩ := hother
      exact ⟨a, ha, hWa, v, w, hne, hactive, hw⟩
    choose a h using hchoose
    let f : badEdges → free := fun e ↦ ⟨a e, (h e).1⟩
    have hf : Function.Injective f := by
      intro e f heq
      have ha : a e = a f := congrArg Subtype.val heq
      obtain ⟨_, hWa, v, w, hne, hv, hw⟩ := h e
      have hm (i : B × Edge) (hi : 0 < W i (a e)) : i ∈ blockIncident v ∩ blockIncident w :=
        Finset.mem_inter.mpr ⟨hv.mem_blockIncident_of_pos hW hH hX hi,
          hw.mem_blockIncident_of_pos hW hH hX hi⟩
      have he := hm e hWa
      have hf := hm f (ha.symm ▸ (h f).2.1)
      have hc := blockIncident_inter_card hne
      exact Subtype.ext (Finset.card_le_one.mp hc _ he _ hf)
    simpa using Fintype.card_le_of_injective f hf
  intro v
  by_contra hv
  have hv' : v ∈ bad := (hbad v).mpr hv
  have hl := card_add_two_lt_incidence_union (V := bad) ⟨v, hv'⟩
  have heq : good.card + bad.card = Fintype.card (B × Vertex) := Finset.card_add_card_compl good
  have heq' : reserved.card + free.card = r := by
    change reserved.card + reservedᶜ.card = r
    simp
  change bad.card + 2 < badEdges.card at hl
  omega

end NLA.NR02.LiuGraph

import NLA.NR02.GraphPrivate

namespace NLA.NR02.LiuGraph

open scoped BigOperators

def cycleEdge (f : Fin 6 → Bool) (j : Fin 6) : Edge := (j, f j, f (j + 1))

def cycleSign (j : Fin 6) : ℤ := if j.val % 2 = 0 then 1 else -1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem cycleStarSum : ∀ (f : Fin 6 → Bool) (v : Vertex),
    (∑ j, cycleSign j * (starBit v (cycleEdge f j) : ℤ)) = 0 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem cycleWindowSum : ∀ (f : Fin 6 → Bool) (t : Label),
    (∑ j, cycleSign j * (windowBit t (cycleEdge f j) : ℤ)) = 1 := by decide

variable {B : Type*}

/-- Alternating sum of the six cycle edges in one chosen block. -/
def cycleAlt (b : B) (f : Fin 6 → Bool) : (B × Edge → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (cycleSign j : ℝ) * x (b, cycleEdge f j)
  map_add' x y := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    dsimp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

theorem cycleAlt_window [DecidableEq B] (b : B) (f : Fin 6 → Bool) (t : B → Label) :
    cycleAlt b f (fun e ↦ blockLimitMatrix e (Sum.inl t)) = 1 := by
  change (∑ j, (cycleSign j : ℝ) * (windowBit (t b) (cycleEdge f j) : ℕ)) = 1
  exact_mod_cast cycleWindowSum f (t b)

theorem cycleAlt_star [DecidableEq B] (b : B) (f : Fin 6 → Bool) (v : B × Vertex) :
    cycleAlt b f (fun e ↦ blockLimitMatrix e (Sum.inr v)) = 0 := by
  rcases v with ⟨a, v⟩
  by_cases h : b = a
  · subst a
    change (∑ j, (cycleSign j : ℝ) * (if (b, cycleEdge f j) ∈ blockIncident (b, v)
      then 1 else 0)) = 0
    have heq (j : Fin 6) : (if (b, cycleEdge f j) ∈ blockIncident (b, v) then (1 : ℝ) else 0) =
        (starBit v (cycleEdge f j) : ℕ) := by
      have hmem : (b, cycleEdge f j) ∈ blockIncident (b, v) ↔ starBit v (cycleEdge f j) = 1 := by
        simp only [blockIncident, Finset.mem_product, Finset.mem_singleton, true_and, incidentEdges,
          Finset.mem_filter, Finset.mem_univ]
      rw [if_congr hmem rfl rfl]
      unfold starBit
      split <;> norm_num
    simp_rw [heq]
    exact_mod_cast cycleStarSum f v
  · have hmiss (j : Fin 6) : (b, cycleEdge f j) ∉ blockIncident (a, v) := by
      simp only [blockIncident, Finset.mem_product, Finset.mem_singleton, h, false_and,
        not_false_eq_true]
    simp [cycleAlt, blockLimitMatrix, hmiss]

theorem window_has_zero : ∀ e : Edge, ∃ t : Label, windowBit t e = 0 := by decide

variable [DecidableEq B] {r : ℕ}
variable {W : Matrix (B × Edge) (Fin r) ℝ} {H : Matrix (Fin r) (LimitColumn B) ℝ}

theorem IsActiveAt.same_block
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {a v w} (hv : IsActiveAt W H a v) (hw : IsActiveAt W H a w) : v.1 = w.1 := by
  obtain ⟨e, he⟩ := hv.1
  have h₁ := (Finset.mem_product.mp (hv.mem_blockIncident_of_pos hW hH hX he)).1
  have h₂ := (Finset.mem_product.mp (hw.mem_blockIncident_of_pos hW hH hX he)).1
  exact (Finset.mem_singleton.mp h₁).symm.trans (Finset.mem_singleton.mp h₂)

/-- The at most two vertices served by a nonzero star generator fit on the
endpoints of a single edge, so a cycle can avoid all of them in its block. -/
theorem exists_cycle_avoiding_active
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {a : Fin r} {b : B} (hactive : ∃ v : Vertex, IsActiveAt W H a (b, v)) :
    ∃ f : Fin 6 → Bool, ∀ v : Vertex, IsActiveAt W H a (b, v) → f v.1 ≠ v.2 := by
  obtain ⟨v, hv⟩ := hactive
  obtain ⟨⟨i, j, x, y⟩, hp⟩ := hv.1
  let f : Fin 6 → Bool := fun u ↦ if u = j then !x else if u = j + 1 then !y else false
  refine ⟨f, fun v hv ↦ ?_⟩
  have he := blockIncident_endpoint.mp (hv.mem_blockIncident_of_pos hW hH hX hp)
  have hne : ∀ t : Fin 6, t + 1 ≠ t := by decide
  rcases he with he | he
  · have hv' : v = (j, x) := congrArg Prod.snd he
    subst v
    cases x <;> simp [f]
  · have hv' : v = (j + 1, y) := congrArg Prod.snd he
    subst v
    cases y <;> simp [f, hne]

theorem cycleAlt_generator_eq_zero_of_away
    (hW : ∀ e a, 0 ≤ W e a) (hH : ∀ a c, 0 ≤ H a c) (hX : blockLimitMatrix = W * H)
    {a v b f} (ha : IsActiveAt W H a v) (haway : v.1 ≠ b ∨ f v.2.1 ≠ v.2.2) :
    cycleAlt b f (fun e ↦ W e a) = 0 := by
  have hz (j : Fin 6) : W (b, cycleEdge f j) a = 0 := by
    by_contra hz
    have hpos := lt_of_le_of_ne (hW _ _) (Ne.symm hz)
    have he := blockIncident_endpoint.mp (ha.mem_blockIncident_of_pos hW hH hX hpos)
    rcases he with he | he
    · change v = (b, j, f j) at he
      simp [he] at haway
    · change v = (b, j + 1, f (j + 1)) at he
      simp [he] at haway
  simp [cycleAlt, hz]

omit [DecidableEq B] in
theorem column_expansion {X : Matrix (B × Edge) (LimitColumn B) ℝ}
    (hX : X = W * H) (c : LimitColumn B) :
    (fun e ↦ X e c) = ∑ a, H a c • fun e ↦ W e a := by
  funext e
  have he : X e c = ∑ a, W e a * H a c := congrFun (congrFun hX e) c
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he

end NLA.NR02.LiuGraph

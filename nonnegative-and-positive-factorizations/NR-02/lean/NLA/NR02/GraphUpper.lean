import NLA.NR02.Rank
import Mathlib.Data.Matrix.Block

namespace NLA.NR02.LiuGraph

open scoped BigOperators

abbrev Vertex := Fin 6 × Bool
abbrev Edge := Fin 6 × Bool × Bool
abbrev Label := Fin 3
abbrev Column := Label × Option Vertex

def evenCluster (s : Label) : Fin 6 := ⟨2 * s.val, by have := s.isLt; omega⟩

def starBit (v : Vertex) (e : Edge) : ℕ :=
  if v = (e.1, e.2.1) ∨ v = (e.1 + 1, e.2.2) then 1 else 0

def labelBit (s : Label) (e : Edge) : ℕ := if e.1 = evenCluster s then 1 else 0

def windowBit (t : Label) (e : Edge) : ℕ :=
  if e.1 = evenCluster t + 2 ∨ e.1 = evenCluster t + 3 ∨ e.1 = evenCluster t + 4 then 1 else 0

def center (t s : Label) : Fin 6 :=
  if s = t + 1 then evenCluster t + 4 else evenCluster t + 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem window_split : ∀ (t s : Label) (e : Edge), s ≠ t →
    windowBit t e = labelBit s e + starBit (center t s, false) e + starBit (center t s, true) e := by
  decide

def matrix (L : ℝ) : Matrix Edge Column ℝ := fun e c ↦
  (windowBit c.1 e : ℝ) + L * (c.2.elim 0 fun v ↦ starBit v e : ℕ)

private noncomputable def starCoeff (L : ℝ) (c : Column) (s : Label) (v : Vertex) : ℝ :=
  (if v.1 = center c.1 s then 1 else 0) + L * (if c.2 = some v then 1 else 0)

private theorem starCoeff_nonneg {L : ℝ} (hL : 0 ≤ L) (c : Column) (s : Label) (v : Vertex) :
    0 ≤ starCoeff L c s v := by
  unfold starCoeff
  apply add_nonneg
  · split <;> norm_num
  · apply mul_nonneg hL
    split <;> norm_num

private theorem matrix_entry_split (L : ℝ) (e : Edge) (c : Column) (s : Label) (hs : s ≠ c.1) :
    matrix L e c = (labelBit s e : ℝ) + ∑ v : Vertex, (starBit v e : ℝ) * starCoeff L c s v := by
  let g (v : Vertex) : ℝ := starBit v e
  have hcluster : (∑ v : Vertex, g v * (if v.1 = center c.1 s then 1 else 0)) =
      g (center c.1 s, false) + g (center c.1 s, true) := by
    rw [Fintype.sum_prod_type]
    simp [mul_ite]
    exact add_comm _ _
  have hprobe : (∑ v : Vertex, g v * (if c.2 = some v then 1 else 0)) =
      (c.2.elim 0 fun v ↦ starBit v e : ℕ) := by
    rcases c with ⟨t, _ | v⟩
    · simp [g]
    · simp [g, mul_ite]
  have hx := congrArg (fun n : ℕ ↦ (n : ℝ)) (window_split c.1 s e hs)
  push_cast at hx
  simp only [matrix, starCoeff, mul_add, Finset.sum_add_distrib]
  have hrearrange : (∑ v : Vertex, (starBit v e : ℝ) *
      (L * (if c.2 = some v then 1 else 0))) =
      L * ∑ v : Vertex, g v * (if c.2 = some v then 1 else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [hrearrange, hprobe]
  change (windowBit c.1 e : ℝ) + _ = (labelBit s e : ℝ) + ((∑ v, g v * _) + _)
  rw [hcluster]
  rw [hx]
  dsimp [g]
  ring

private def soloLabel (t : Label) : Bool := t = 0

private def asLabel (b : Bool) : Label := if b then 1 else 0

private theorem soloLabel_ne : ∀ t : Label, asLabel (soloLabel t) ≠ t := by decide

theorem nonnegativeRank_matrix_le (L : ℝ) (hL : 0 ≤ L) : nonnegativeRank (matrix L) ≤ 14 := by
  let W : Matrix Edge (Vertex ⊕ Bool) ℝ :=
    fun e g ↦ Sum.elim (fun v ↦ starBit v e) (fun b ↦ labelBit (asLabel b) e) g
  let H : Matrix (Vertex ⊕ Bool) Column ℝ := fun g c ↦
    Sum.elim (starCoeff L c (asLabel (soloLabel c.1))) (fun b ↦ if b = soloLabel c.1 then 1 else 0) g
  have hW : ∀ e a, 0 ≤ W e a := by
    rintro e (v | b) <;> simp [W]
  have hH : ∀ a c, 0 ≤ H a c := by
    rintro (v | b) c
    · exact starCoeff_nonneg hL _ _ _
    · simp [H, apply_ite (fun x : ℝ ↦ 0 ≤ x)]
  have hprod (e c) : matrix L e c = ∑ a, W e a * H a c := by
    rw [matrix_entry_split L e c _ (soloLabel_ne c.1), Fintype.sum_sum_type]
    simp [W, H, mul_ite, add_comm]
  have h := nonnegativeRank_le_card W H hW hH hprod
  simpa [Vertex] using h

private def commonLabel (a b : Label) : Label :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private theorem commonLabel_ne : ∀ a b, commonLabel a b ≠ a ∧ commonLabel a b ≠ b := by decide

theorem nonnegativeRank_stack_matrix_le (L : ℝ) (hL : 0 ≤ L) :
    nonnegativeRank (stack (matrix L) (matrix L)) ≤ 27 := by
  let W : Matrix (Edge ⊕ Edge) ((Vertex ⊕ Vertex) ⊕ Label) ℝ := fun e g ↦
    match e, g with
      | .inl i, .inl (.inl v) => starBit v i
      | .inr i, .inl (.inr v) => starBit v i
      | .inl i, .inr s => labelBit s i
      | .inr i, .inr s => labelBit s i
      | _, _ => 0
  let H : Matrix ((Vertex ⊕ Vertex) ⊕ Label) (Column × Column) ℝ := fun g c ↦
    let s := commonLabel c.1.1 c.2.1
    match g with
    | .inl (.inl v) => starCoeff L c.1 s v
    | .inl (.inr v) => starCoeff L c.2 s v
    | .inr l => if l = s then 1 else 0
  have hW : ∀ e g, 0 ≤ W e g := by
    rintro (e | e) ((v | v) | s) <;> simp [W]
  have hH : ∀ a c, 0 ≤ H a c := by
    rintro ((v | v) | s) c
    · exact starCoeff_nonneg hL _ _ _
    · exact starCoeff_nonneg hL _ _ _
    · simp [H, apply_ite (fun x : ℝ ↦ 0 ≤ x)]
  have hprod (e c) : stack (matrix L) (matrix L) e c = ∑ a, W e a * H a c := by
    let s := commonLabel c.1.1 c.2.1
    rcases e with i | i
    · change matrix L i c.1 = _
      rw [matrix_entry_split L i c.1 s (commonLabel_ne _ _).1]
      simp [W, H, s, Fintype.sum_sum_type, mul_ite, add_comm]
    · change matrix L i c.2 = _
      rw [matrix_entry_split L i c.2 s (commonLabel_ne _ _).2]
      simp [W, H, s, Fintype.sum_sum_type, mul_ite, add_comm]
  have h := nonnegativeRank_le_card W H hW hH hprod
  simpa [Vertex, Label] using h

end NLA.NR02.LiuGraph

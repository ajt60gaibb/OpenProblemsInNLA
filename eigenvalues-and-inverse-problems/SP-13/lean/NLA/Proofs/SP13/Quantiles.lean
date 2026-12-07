import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Shifted counting inequalities bound the transport cost of clipped ordered lists. -/

open scoped BigOperators

namespace NLA.Proofs.SP13

variable {n : ℕ}

/-- The number of entries strictly above a real threshold. -/
noncomputable def greaterCount (a : Fin n → ℝ) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => t < a i)).card

private theorem le_shifted_of_greaterCount (a b : Fin n → ℝ) (ha : Antitone a) (hb : Antitone b)
    {s : ℝ} {r : ℕ} (hcount : ∀ t, greaterCount a (t + s) ≤ greaterCount b t + r)
    (i : Fin n) (hi : r ≤ i.val) :
    a i ≤ b ⟨i.val - r, by omega⟩ + s := by
  classical
  let j : Fin n := ⟨i.val - r, by omega⟩
  change a i ≤ b j + s
  by_contra! h
  have hA : i.val + 1 ≤ greaterCount a (b j + s) := by
    have hcard : (Finset.univ.filter (fun l : Fin n => l.val < i.val + 1)).card = i.val + 1 := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
    rw [← hcard]
    apply Finset.card_le_card
    intro l hl
    have hl' := (Finset.mem_filter.mp hl).2
    have hli : l ≤ i := by
      change l.val ≤ i.val
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans_le (ha hli)⟩
  have hB : greaterCount b (b j) ≤ j.val := by
    have hcard : (Finset.univ.filter (fun l : Fin n => l.val < j.val)).card = j.val := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right j.isLt.le]
    rw [← hcard]
    apply Finset.card_le_card
    intro l hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hl' := (Finset.mem_filter.mp hl).2
    by_contra! hlj
    exact (not_lt.mpr (hb hlj)) hl'
  have hc := hcount (b j)
  have hj : j.val = i.val - r := rfl
  omega

/-- Clip a real value to the closed symmetric interval. -/
noncomputable def clip (M x : ℝ) : ℝ := max (-M) (min M x)

theorem clip_eq_self {M x : ℝ} (hl : -M ≤ x) (hr : x ≤ M) : clip M x = x := by
  simp [clip, hl, hr]

private theorem clip_monotone (M : ℝ) : Monotone (clip M) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private theorem clip_bounds {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    -M ≤ clip M x ∧ clip M x ≤ M := by
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_le_add {M x y s : ℝ} (hs : 0 ≤ s) (h : x ≤ y + s) :
    clip M x ≤ clip M y + s := by
  apply (clip_monotone M h).trans
  unfold clip
  apply max_le
  · linarith [le_max_left (-M) (min M y)]
  · have hm : min M (y + s) ≤ min M y + s := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith) le_rfl
    exact hm.trans (add_le_add_left (le_max_right (-M) (min M y)) s)

private noncomputable def padShift (a : Fin n → ℝ) (M : ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  if h : r ≤ i.val then a ⟨i.val - r, by have := i.isLt; omega⟩ else M

private theorem le_padShift (a : Fin n → ℝ) (ha : Antitone a) (M : ℝ) (r : ℕ)
    (hu : ∀ i, a i ≤ M) (i : Fin n) : a i ≤ padShift a M r i := by
  unfold padShift
  split_ifs with hi
  · apply ha
    change i.val - r ≤ i.val
    omega
  · exact hu i

private theorem sum_padShift_sub_le (a : Fin n → ℝ) (M : ℝ) (r : ℕ)
    (hr : r ≤ n) (hl : ∀ i, -M ≤ a i) :
    (∑ i, (padShift a M r i - a i)) ≤ 2 * M * r := by
  let b (i : ℕ) : ℝ := if h : i < n then a ⟨i, h⟩ else 0
  let p (i : ℕ) : ℝ := if r ≤ i then b (i - r) else M
  have ha : (∑ i : Fin n, a i) = ∑ i ∈ Finset.range n, b i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => by simp [b, i.isLt])
  have hp : (∑ i : Fin n, padShift a M r i) = ∑ i ∈ Finset.range n, p i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : r ≤ i.val <;>
      simp [padShift, p, b, hi, show i.val - r < n by have := i.isLt; omega]
  have hsplit : (∑ i ∈ Finset.range n, p i) = (r : ℝ) * M + ∑ i ∈ Finset.range (n - r), b i := by
    have heq : n = r + (n - r) := by omega
    conv_lhs => rw [heq, Finset.sum_range_add]
    congr 1
    · have hconst : (∑ i ∈ Finset.range r, p i) = ∑ _i ∈ Finset.range r, M := by
        exact Finset.sum_congr rfl (fun i hi => by simp [p, not_le.mpr (Finset.mem_range.mp hi)])
      simpa using hconst
    · apply Finset.sum_congr rfl
      intro i _
      simp [p]
  have hsum := Finset.sum_range_add_sum_Ico b (show n - r ≤ n by omega)
  have hlower : -(r : ℝ) * M ≤ ∑ i ∈ Finset.Ico (n - r) n, b i := by
    calc
      _ = ∑ _i ∈ Finset.Ico (n - r) n, -M := by
        simp [Nat.card_Ico, Nat.sub_sub_self hr]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hil := (Finset.mem_Ico.mp hi).2
        simpa [b, hil] using hl ⟨i, hil⟩
  rw [Finset.sum_sub_distrib, ha, hp, hsplit, ← hsum]
  linarith

/-- If upper counts compare after a shift in both directions, the two
ordered, clipped lists differ in total by at most n times the shift plus four
times the clipping radius and lost dimension. -/
theorem sum_abs_clip_sub_le (a b : Fin n → ℝ) (ha : Antitone a) (hb : Antitone b)
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) {r : ℕ} (hr : r ≤ n)
    (hAB : ∀ t, greaterCount a (t + s) ≤ greaterCount b t + r)
    (hBA : ∀ t, greaterCount b (t + s) ≤ greaterCount a t + r) :
    (∑ i, |clip M (a i) - clip M (b i)|) ≤ (n : ℝ) * s + 4 * M * r := by
  let A (i : Fin n) := clip M (a i)
  let B (i : Fin n) := clip M (b i)
  have ha' : Antitone A := fun _ _ hij => clip_monotone M (ha hij)
  have hb' : Antitone B := fun _ _ hij => clip_monotone M (hb hij)
  have hAu (i : Fin n) := (clip_bounds hM (a i)).2
  have hBu (i : Fin n) := (clip_bounds hM (b i)).2
  have hA (i : Fin n) : A i ≤ padShift B M r i + s := by
    unfold padShift
    split_ifs with hi
    · exact clip_le_add hs (le_shifted_of_greaterCount a b ha hb hAB i hi)
    · linarith [hAu i]
  have hB (i : Fin n) : B i ≤ padShift A M r i + s := by
    unfold padShift
    split_ifs with hi
    · exact clip_le_add hs (le_shifted_of_greaterCount b a hb ha hBA i hi)
    · linarith [hBu i]
  change (∑ i, |A i - B i|) ≤ _
  calc
    _ ≤ ∑ i, ((padShift A M r i - A i) + (padShift B M r i - B i) + s) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_le]
      have hap := le_padShift A ha' M r hAu i
      have hbp := le_padShift B hb' M r hBu i
      constructor <;> linarith only [hA i, hB i, hap, hbp]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h₁ := sum_padShift_sub_le A M r hr (fun i => (clip_bounds hM (a i)).1)
      have h₂ := sum_padShift_sub_le B M r hr (fun i => (clip_bounds hM (b i)).1)
      linarith only [h₁, h₂]

#print axioms sum_abs_clip_sub_le

end NLA.Proofs.SP13

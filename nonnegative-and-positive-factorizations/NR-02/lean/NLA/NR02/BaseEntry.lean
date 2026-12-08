import NLA.NR02.BasePotentials

namespace NLA.NR02.LiuBase

open LiuGraph

def pairIndex (e : Edge) : Pair :=
  if e.1.val % 2 = 0 then
    ((⟨e.1.val / 2, by have := e.1.isLt; omega⟩, e.2.1),
     (⟨e.1.val / 2, by have := e.1.isLt; omega⟩, e.2.2))
  else
    ((⟨(e.1 + 1).val / 2, by have := (e.1 + 1).isLt; omega⟩, e.2.2),
     (⟨e.1.val / 2, by have := e.1.isLt; omega⟩, e.2.1))

theorem pairIndex_inj : Function.Injective pairIndex := by
  change ∀ e₁ e₂, pairIndex e₁ = pairIndex e₂ → e₁ = e₂
  decide

theorem evenNode_inj : Function.Injective evenNode := by
  change ∀ v w, evenNode v = evenNode w → v = w
  decide

theorem oddNode_inj : Function.Injective oddNode := by
  change ∀ v w, oddNode v = oddNode w → v = w
  decide

theorem even_odd_ne : ∀ v w, evenNode v ≠ oddNode w := by decide

theorem even_or_odd : ∀ v : Vertex, (∃ s, evenNode s = v) ∨ (∃ s, oddNode s = v) := by decide

theorem pairIndex_shift :
    ∀ (t : Label) (e : Edge), let a := pairIndex e
      gamma a.1.1 a.2.1 + shiftInt t (evenNode a.1) + shiftInt t (oddNode a.2) = (windowBit t e : ℤ) := by
  decide

theorem pairIndex_star :
    ∀ (v : Vertex) (e : Edge), let a := pairIndex e
      (if v = evenNode a.1 then 1 else 0) + (if v = oddNode a.2 then 1 else 0) = starBit v e := by
  decide

theorem rowPair_fullPoint (L : ℝ) (e : Edge) (c : Column) :
    rowPair (pairIndex e) (fullPoint L c) = matrix L e c := by
  let a := pairIndex e
  change rowPair a (gauge (rawPoint L c)) = _
  rw [rowPair_gauge]
  have hshift : (gamma a.1.1 a.2.1 : ℝ) + (shiftInt c.1 (evenNode a.1) : ℝ) +
        (shiftInt c.1 (oddNode a.2) : ℝ) = (windowBit c.1 e : ℝ) := by
    exact_mod_cast pairIndex_shift c.1 e
  rcases c with ⟨t, _ | v⟩
  · simp [rowPair, rawPoint, matrix]
    linarith only [hshift]
  · have hstar : (if v = evenNode a.1 then (1 : ℝ) else 0) +
        (if v = oddNode a.2 then 1 else 0) = (starBit v e : ℝ) := by
      exact_mod_cast pairIndex_star v e
    simp only [rowPair, rawPoint, Option.some.injEq, matrix, Option.elim] at *
    have he (w : Vertex) : (if v = w then L else 0) =
        L * (if v = w then (1 : ℝ) else 0) := by split <;> simp
    rw [he, he]
    nlinarith only [hshift, congrArg (fun z : ℝ => L * z) hstar]

def probeBit (o : Option Vertex) (e : Edge) : ℕ := o.elim 0 fun v => starBit v e

theorem windows_inj : Function.Injective (fun t : Label => fun e : Edge => windowBit t e) := by
  intro a b h
  have ht : ∀ i j : Label, (∀ e : Edge, windowBit i e = windowBit j e) → i = j := by decide
  exact ht a b (congrFun h)

theorem probes_inj : Function.Injective (fun o : Option Vertex => fun e : Edge => probeBit o e) := by
  intro a b h
  have ht : ∀ i j : Option Vertex, (∀ e : Edge, probeBit i e = probeBit j e) → i = j := by decide
  exact ht a b (congrFun h)

theorem window_le_one : ∀ t e, windowBit t e ≤ 1 := by decide

theorem probe_le_one : ∀ o e, probeBit o e ≤ 1 := by decide

private theorem bits_eq_of_entry {L : ℝ} (hL : 1 < L) {a b x y : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (h : (a : ℝ) + L * x = (b : ℝ) + L * y) : a = b ∧ x = y := by
  interval_cases a <;> interval_cases b <;> interval_cases x <;> interval_cases y
  all_goals norm_num at h
  all_goals norm_num <;> linarith only [hL, h]

theorem fullPoint_inj {L : ℝ} (hL : 1 < L) : Function.Injective (fullPoint L) := by
  intro c d h
  have he (e : Edge) := congrArg (rowPair (pairIndex e)) h
  simp only [rowPair_fullPoint] at he
  have hbits (e : Edge) : windowBit c.1 e = windowBit d.1 e ∧ probeBit c.2 e = probeBit d.2 e :=
    bits_eq_of_entry hL (window_le_one _ _) (window_le_one _ _) (probe_le_one _ _) (probe_le_one _ _) (he e)
  exact Prod.ext (windows_inj (funext fun e => (hbits e).1)) (probes_inj (funext fun e => (hbits e).2))

end NLA.NR02.LiuBase

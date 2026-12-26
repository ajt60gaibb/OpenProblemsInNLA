import NLA.NR02.BaseMinTable
import NLA.NR02.GraphUpper

namespace NLA.NR02.LiuBase

open scoped BigOperators
open LiuGraph

abbrev Side := Label × Bool
abbrev Pair := Side × Side

def evenNode (s : Side) : Vertex := (evenCluster s.1, s.2)
def oddNode (s : Side) : Vertex := (evenCluster s.1 + 1, s.2)
def gaugeNode : Vertex := (5, false)

def gamma (i j : Label) : ℤ :=
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ (j = 1 ∨ j = 2)) then 1 else 0

def shiftInt (t : Label) (v : Vertex) : ℤ :=
  if t = 0 then 0 else if t = 1 then
    if v.1 = 0 then 1 else if v.1 = 3 then -1 else 0
  else
    if v.1 = 1 then 1 else if v.1 = 4 then -1 else 0

def signInt (v : Vertex) : ℤ := if v.1.val % 2 = 0 then 1 else -1

def rowPair (a : Pair) (y : Vertex → ℝ) : ℝ :=
  y (evenNode a.1) + y (oddNode a.2) + gamma a.1.1 a.2.1

def PairFeasible (y : Vertex → ℝ) : Prop := ∀ a, 0 ≤ rowPair a y

def twinMin (y : Vertex → ℝ) (j : Fin 6) := min (y (j, false)) (y (j, true))

theorem pairFeasible_iff (y : Vertex → ℝ) : PairFeasible y ↔ MinTable (twinMin y) := by
  have hh (i j : Label) : (∀ b b', 0 ≤ rowPair ((i, b), (j, b')) y) ↔
      -(gamma i j : ℝ) ≤ twinMin y (evenCluster i) + twinMin y (evenCluster j + 1) := by
    let x b := y (evenNode (i, b))
    let z b := y (oddNode (j, b))
    have he := forall_twins_iff x z (-(gamma i j : ℝ))
    simpa only [x, z, evenNode, oddNode, rowPair, twinMin, neg_le_iff_add_nonneg,
      add_comm (gamma i j : ℝ)] using he
  constructor
  · intro h
    have hg (i j : Label) := (hh i j).mp (fun b b' => h ((i, b), (j, b')))
    exact ⟨by simpa [gamma, evenCluster] using hg 0 0,
      by simpa [gamma, evenCluster] using hg 0 1,
      by simpa [gamma, evenCluster] using hg 0 2,
      by simpa [gamma, evenCluster] using hg 1 0,
      by norm_num [gamma, evenCluster] at *; exact hg 1 1,
      by simpa [gamma, evenCluster] using hg 1 2,
      by simpa [gamma, evenCluster] using hg 2 0,
      by norm_num [gamma, evenCluster] at *; exact hg 2 1,
      by norm_num [gamma, evenCluster] at *; exact hg 2 2⟩
  · rintro ⟨h01, h03, h05, h21, h23, h25, h41, h43, h45⟩ ⟨⟨i, b⟩, ⟨j, b'⟩⟩
    apply (hh i j).mpr ?_ b b'
    fin_cases i <;> fin_cases j <;>
      norm_num [gamma, evenCluster, Fin.ext_iff, Fin.add_def]
    all_goals assumption

/-- The triangle plus the nonnegative bounded potentials, in Liu's chosen gauge. -/
theorem exists_nonneg_potential {y : Vertex → ℝ} (hy : PairFeasible y) :
    ∃ α β a : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
      ∀ v, 0 ≤ y v - α * (shiftInt 1 v : ℝ) - β * (shiftInt 2 v : ℝ) + a * (signInt v : ℝ) := by
  obtain ⟨α, β, a, hα, hβ, hab, h3, h0, h4, h1, h2, h5⟩ :=
    (minTable_iff (twinMin y)).mp ((pairFeasible_iff y).mp hy)
  refine ⟨α, β, a, hα, hβ, hab, ?_⟩
  rintro ⟨j, b⟩
  have hmin : twinMin y j ≤ y (j, b) := by cases b <;> simp [twinMin]
  fin_cases j <;> norm_num [shiftInt, signInt, Fin.ext_iff] at *
  · linarith only [h0, hmin]
  · linarith only [h1, hmin]
  · change twinMin y 2 ≤ y (2, b) at hmin
    change 0 ≤ (y (2, b) + a)
    linarith only [h2, hmin]
  · change twinMin y 3 ≤ y (3, b) at hmin
    change a ≤ y (3, b) + α
    linarith only [h3, hmin]
  · change twinMin y 4 ≤ y (4, b) at hmin
    change 0 ≤ (y (4, b) + β + a)
    linarith only [h4, hmin]
  · change twinMin y 5 ≤ y (5, b) at hmin
    change a ≤ y (5, b)
    linarith only [h5, hmin]

theorem sign_gauge : signInt gaugeNode = -1 := by decide

theorem shift_gauge (t : Label) : shiftInt t gaugeNode = 0 := by fin_cases t <;> decide

theorem sign_even (s : Side) : signInt (evenNode s) = 1 := by
  rcases s with ⟨j, b⟩
  fin_cases j <;> cases b <;> decide

theorem sign_odd (s : Side) : signInt (oddNode s) = -1 := by
  rcases s with ⟨j, b⟩
  fin_cases j <;> cases b <;> decide

theorem sum_sign_int : ∑ v : Vertex, signInt v = 0 := by decide

theorem sum_shift_int (t : Label) : ∑ v : Vertex, shiftInt t v = 0 := by fin_cases t <;> decide

theorem gamma_mem (i j : Label) : gamma i j = 0 ∨ gamma i j = 1 := by
  unfold gamma
  split <;> simp

theorem shift_pair_nonneg_int :
    ∀ (t i j : Label) (b b' : Bool),
      0 ≤ gamma i j + shiftInt t (evenNode (i, b)) + shiftInt t (oddNode (j, b')) := by
  decide

theorem pair_tight_even :
    ∀ (t j : Label) (b b' : Bool), gamma t j + shiftInt t (evenNode (t, b)) +
        shiftInt t (oddNode (j, b')) = 0 := by decide

theorem pair_tight_odd :
    ∀ (t i : Label) (b b' : Bool), gamma i t + shiftInt t (evenNode (i, b)) +
        shiftInt t (oddNode (t, b')) = 0 := by decide

def rawPoint (L : ℝ) (c : Column) (v : Vertex) : ℝ :=
  (shiftInt c.1 v : ℝ) + if c.2 = some v then L else 0

def gauge (y : Vertex → ℝ) (v : Vertex) : ℝ :=
  y v + y gaugeNode * (signInt v : ℝ)

def fullPoint (L : ℝ) (c : Column) : Vertex → ℝ := gauge (rawPoint L c)

theorem gauge_at (y : Vertex → ℝ) : gauge y gaugeNode = 0 := by
  simp [gauge, sign_gauge]

theorem rowPair_gauge (a : Pair) (y : Vertex → ℝ) : rowPair a (gauge y) = rowPair a y := by
  simp only [rowPair, gauge, sign_even, sign_odd, Int.cast_one, Int.cast_neg]
  ring

theorem sum_gauge (y : Vertex → ℝ) : ∑ v, gauge y v = ∑ v, y v := by
  have hs : ∑ v : Vertex, (signInt v : ℝ) = 0 := by exact_mod_cast sum_sign_int
  simp only [gauge, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero, add_zero]

theorem sum_rawPoint (L : ℝ) (c : Column) :
    ∑ v : Vertex, rawPoint L c v = c.2.elim 0 (fun _ => L) := by
  have hs : ∑ v : Vertex, (shiftInt c.1 v : ℝ) = 0 := by
    exact_mod_cast sum_shift_int c.1
  simp only [rawPoint, Finset.sum_add_distrib, hs, zero_add]
  rcases c with ⟨t, _ | v⟩
  · simp
  · simp

end NLA.NR02.LiuBase

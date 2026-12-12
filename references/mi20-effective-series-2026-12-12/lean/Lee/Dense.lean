import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Lattice

/-! Finite rational grids for complex matrix tuples, with simultaneous approximation. -/

set_option autoImplicit false

open Filter Topology
noncomputable section

namespace Lee

/-- Each real coordinate is encoded by a signed numerator and positive denominator. -/
abbrev FracCode (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1)

def fracValue {k : ℕ} (a : FracCode k) : ℝ :=
  ((a.1.val : ℝ) - a.2.1.val) / ((a.2.2.val + 1 : ℕ) : ℝ)

def complexValue {k : ℕ} (a : FracCode k × FracCode k) : ℂ :=
  (fracValue a.1 : ℂ) + (fracValue a.2 : ℂ) * Complex.I

abbrev TupleCode (k m n : ℕ) :=
  Fin m → Fin n → Fin n → (FracCode k × FracCode k)

def tupleValue {k m n : ℕ} (a : TupleCode k m n) : Fin m → Matrix (Fin n) (Fin n) ℂ :=
  fun i => Matrix.of (fun j l => complexValue (a i j l))

/-- The real and imaginary parts of the entries range over fractions with numerator
in [-k,k] and denominator in [1,k+1]. Duplicate representations are removed. -/
def grid (k m n : ℕ) : Finset (Fin m → Matrix (Fin n) (Fin n) ℂ) := by
  classical
  exact Finset.univ.image (tupleValue (k := k) (m := m) (n := n))

theorem tupleValue_mem_grid {k m n : ℕ} (a : TupleCode k m n) :
    tupleValue a ∈ grid k m n := by
  classical
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩

theorem grid_nonempty (k m n : ℕ) : (grid k m n).Nonempty :=
  ⟨_, tupleValue_mem_grid (default : TupleCode k m n)⟩

private def widen {k l : ℕ} (h : k ≤ l) (a : FracCode k) : FracCode l :=
  (a.1.castLE (Nat.succ_le_succ h), a.2.1.castLE (Nat.succ_le_succ h),
    a.2.2.castLE (Nat.succ_le_succ h))

theorem grid_mono (m n : ℕ) : Monotone (fun k => grid k m n) := by
  classical
  intro k l h A hA
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
  exact tupleValue_mem_grid (k := l) (m := m) (n := n)
    (fun i j t => (widen h (a i j t).1, widen h (a i j t).2))

private theorem eventually_frac (q : ℚ) :
    ∀ᶠ k in atTop, ∃ a : FracCode k, fracValue a = (q : ℝ) := by
  filter_upwards [eventually_ge_atTop q.num.toNat, eventually_ge_atTop (-q.num).toNat,
    eventually_ge_atTop q.den] with k hk₁ hk₂ hk₃
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  refine ⟨(⟨q.num.toNat, Nat.lt_succ_of_le hk₁⟩,
    ⟨(-q.num).toNat, Nat.lt_succ_of_le hk₂⟩,
    ⟨q.den-1, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hk₃)⟩), ?_⟩
  simp only [fracValue, hd, Rat.cast_def]
  congr 1
  exact_mod_cast Int.toNat_sub_toNat_neg q.num

private def nearest (x : ℝ) (k : ℕ) : FracCode k :=
  Classical.choose (Finite.exists_min (fun a : FracCode k => |x - fracValue a|))

private theorem nearest_tendsto (x : ℝ) :
    Tendsto (fun k => fracValue (nearest x k)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q, hq⟩ := exists_rat_near x hε
  filter_upwards [eventually_frac q] with k hk
  obtain ⟨a, ha⟩ := hk
  rw [dist_comm, Real.dist_eq]
  have h := Classical.choose_spec (Finite.exists_min (fun b : FracCode k => |x - fracValue b|)) a
  exact lt_of_le_of_lt h (ha.symm ▸ hq)

theorem exists_tendsto_grid {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    ∃ f : ℕ → Fin m → Matrix (Fin n) (Fin n) ℂ,
      (∀ k, f k ∈ grid k m n) ∧ Tendsto f atTop (𝓝 A) := by
  let a : (k : ℕ) → TupleCode k m n := fun k i j l =>
    (nearest (A i j l).re k, nearest (A i j l).im k)
  refine ⟨fun k => tupleValue (a k), fun k => tupleValue_mem_grid (a k), ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun k j l => complexValue (a k i j l)) atTop (𝓝 (fun j l => A i j l))
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro l
  have h := (nearest_tendsto (A i j l).re).ofReal.add
    ((nearest_tendsto (A i j l).im).ofReal.mul_const Complex.I)
  rw [Complex.re_add_im] at h
  exact h

/-- Each complex entry has at most six independent bounded integer indices. -/
theorem grid_card_le (k m n : ℕ) : (grid k m n).card ≤ (k+1)^(6*n*n*m) := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ]
  simp only [TupleCode, FracCode, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [pow_mul, pow_mul _ (6*n), pow_mul _ 6 n]
  exact le_of_eq (by ring)

end Lee

import Lee.Basic
import Lee.Schatten
import Lee.Dense
import Lee.Moment
import Mathlib.Data.Finset.Sigma

/-!
Finite grid tests for all orders together. The approximation step passes the
undivided inequality to a limit. It does not divide by a possibly vanishing
denominator in a continuity argument.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
open NLA.MI20 Filter Topology

namespace Lee

variable {m n : ℕ} {p c : ℝ}

/-- The disjoint union tags every matrix tuple by its order. -/
abbrev Sample (m : ℕ) := Σ n : ℕ, Tuple m n

def samples (m k : ℕ) : Finset (Sample m) :=
  (Finset.range (k+1)).sigma (fun n => grid k m n)

def score (p : ℝ) (x : Sample m) : ℝ := ratio p x.2

theorem sample_mem {A : Tuple m n} {k : ℕ} (hn : n ≤ k) (h : A ∈ grid k m n) :
    (⟨n,A⟩ : Sample m) ∈ samples m k :=
  Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), h⟩

theorem samples_nonempty (m k : ℕ) : (samples m k).Nonempty := by
  obtain ⟨B,hB⟩ := grid_nonempty k m 0
  exact ⟨_, sample_mem (Nat.zero_le k) hB⟩

theorem score_nonneg (m : ℕ) (p : ℝ) (x : Sample m) : 0 ≤ score p x :=
  ratio_nonneg _ _

theorem continuous_num (m n : ℕ) (hp : 0 < p) :
    Continuous (num (m:=m) (n:=n) p) := by
  unfold num
  exact (continuous_schattenNorm n hp).comp
    (continuous_finsetSum _ (fun i _ => continuous_apply i))

theorem continuous_den (m n : ℕ) (hp : 0 < p) :
    Continuous (den (m:=m) (n:=n) p) := by
  have hh (i : Fin m) : Continuous (fun A : Tuple m n => matrixAbs (A i)) :=
    Continuous.comp (f := fun A : Tuple m n => A i) (g := matrixAbs) (continuous_matrixAbs n) (continuous_apply i)
  have ht : Continuous (fun A : Tuple m n => ∑ i, matrixAbs (A i)) :=
    continuous_finsetSum Finset.univ (fun i _ => hh i)
  exact (continuous_schattenNorm n hp).comp ht

/-- It suffices to test a proposed bound on the explicit finite grids.
The auxiliary bound only controls the case of zero denominator. -/
theorem sharp_le_of_samples (hp : 0 < p) {b : ℝ}
    (hb : ∀ {n : ℕ} (A : Tuple m n), num p A ≤ b * den p A)
    (h : ∀ k, ∀ x ∈ samples m k, score p x ≤ c) :
    sharp m p ≤ c := by
  obtain ⟨x,hx⟩ := samples_nonempty m 0
  have hc := (score_nonneg m p x).trans (h 0 x hx)
  apply sharp_le hc
  intro n A
  obtain ⟨f,hf,ht⟩ := exists_tendsto_grid A
  have hn := ((continuous_num m n hp).tendsto A).comp ht
  have hd := ((continuous_den m n hp).tendsto A).comp ht
  apply le_of_tendsto_of_tendsto hn (tendsto_const_nhds.mul hd)
  filter_upwards [eventually_ge_atTop n] with k hk
  change num p (f k) ≤ c * den p (f k)
  rcases (den_nonneg p (f k)).eq_or_lt with he|hl
  · simpa only [← he, mul_zero] using hb (f k)
  · have hh := h k ⟨n,f k⟩ (sample_mem hk (hf k))
    simp only [score, ratio] at hh
    exact (div_le_iff₀ hl).mp hh

/-- Finite-order, finite-sum approximant. No supremum occurs in its definition. -/
def approx (m : ℕ) (p : ℝ) : ℕ → ℝ :=
  moment (samples m) (score p)

theorem approx_mono (m : ℕ) (p : ℝ) : Monotone (approx m p) :=
  moment_mono (samples m) (score p) (score_nonneg m p)

theorem approx_nonneg (m : ℕ) (p : ℝ) (k : ℕ) : 0 ≤ approx m p k :=
  moment_nonneg (samples m) (score p) (score_nonneg m p) k

/-- The lower estimate for any particular rational test, at all later steps. -/
theorem sample_lower {i k : ℕ} (hik : i ≤ k) {A : Tuple m n}
    (hn : n ≤ i) (hA : A ∈ grid i m n) (p : ℝ) :
    atomWeight (samples m) i ^ (((2:ℝ)^k)⁻¹) * ratio p A ≤ approx m p k :=
  by
    have hh := le_moment (samples m) (score p) (score_nonneg m p) hik
      (x := ⟨n,A⟩) (sample_mem hn hA)
    simpa only [score, approx] using hh

end Lee

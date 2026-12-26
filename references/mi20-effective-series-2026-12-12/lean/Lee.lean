import Lee.Unrestricted
import Lee.DirectSeries
import Lee.Paper

/-!
# MI-20, sharp dimension-independent constants

The theorem Lee.solution identifies the least coefficient for the entire
range of matrix sizes with an absolutely convergent series of finite sums.
The term at order Direct.order m j has additive error at most 3 / 2^(j+2).
The separate schedule of order j+1 in Lee.exact_series gives the same value.
The quantitative order estimate is Lee.logarithmic in Lee/Unrestricted.lean.
-/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20

/-- Each approximant is a finite power mean of ratios, independent of the optimum. -/
def U (m : ℕ) (p : ℝ) (j : ℕ) : ℝ := Direct.term m (j+1) p j

def answer (m : ℕ) (p : ℝ) : ℝ :=
  U m p 0 + ∑' j, (U m p (j+1) - U m p j)

/-- Direct finite-sum series for the exact domain of MI-20. -/
theorem exact_series {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    Summable (fun j => |U m p (j+1) - U m p j|) ∧
    sSup {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∑ i, matrixAbs (A i)) ≠ 0 ∧
      r = schattenNorm p (∑ i, A i) / schattenNorm p (∑ i, matrixAbs (A i))}
      = answer m p :=
  Direct.series hm hp hp'

/-- The two independently specified series have the same value. -/
theorem answer_eq_series {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    answer m p = seriesValue m p :=
  (exact_series hm hp hp').2.symm.trans (mi20 hm hp hp')

/-- All orders, all tuples, and all real competing coefficients. -/
theorem optimal {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    IsLeast {c : ℝ | ∀ {n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
      schattenNorm p (∑ i, A i) ≤ c * schattenNorm p (∑ i, matrixAbs (A i))}
      (answer m p) := by
  rw [answer_eq_series hm hp hp']
  exact series_isLeast_all (by omega) hp.le hp'.le

/-- Every smaller proposal fails on a tuple with rational real and imaginary parts. -/
theorem refutation {m : ℕ} {p c : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (hlt : c < answer m p) :
    ∃ (k n : ℕ) (A : Tuple m n), 1 ≤ n ∧ n ≤ k ∧ A ∈ grid k m n ∧
      (∑ i, matrixAbs (A i)) ≠ 0 ∧ 0 < den p A ∧ c < ratio p A := by
  rw [answer_eq_series hm hp hp'] at hlt
  exact smaller_ratio_witness (by omega) hp.le hp'.le hlt

/-- Identification with the direct series indexed by consecutive orders. -/
theorem effectiveAnswer_eq {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    effectiveAnswer m p = answer m p := by
  rw [effectiveAnswer_eq_sharp hm hp hp', answer_eq_series hm hp hp',
    series_eq_sharp (by omega) hp.le hp'.le]

/-- MI-20 with the original domain, least-coefficient property, absolute
convergence and an explicit error for every finite sum. -/
theorem solution {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    sSup {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∑ i, matrixAbs (A i)) ≠ 0 ∧
      r = schattenNorm p (∑ i, A i) / schattenNorm p (∑ i, matrixAbs (A i))}
      = effectiveAnswer m p ∧
    IsLeast {c : ℝ | ∀ {n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
      schattenNorm p (∑ i, A i) ≤ c * schattenNorm p (∑ i, matrixAbs (A i))}
      (effectiveAnswer m p) ∧
    Summable (fun j => |approximant m p (j+1) - approximant m p j|) ∧
    ∀ j : ℕ, 0 ≤ effectiveAnswer m p - approximant m p j ∧
      effectiveAnswer m p - approximant m p j ≤ 3 / (2:ℝ)^(j+2) := by
  have he := effectiveAnswer_eq hm hp hp'
  have hs := effective_series hm hp hp'
  refine ⟨(exact_series hm hp hp').2.trans he.symm, ?_, hs.2.2, ?_⟩
  · rw [he]
    exact optimal hm hp hp'
  · intro j
    rw [effectiveAnswer_eq_sharp hm hp hp']
    simpa only [gridTol, div_eq_mul_inv] using hs.1 j

/-- The j-th finite partial sum has exactly the advertised precision. -/
theorem truncation {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (j : ℕ) :
    let S := approximant m p 0 +
      ∑ i ∈ Finset.range j, (approximant m p (i+1) - approximant m p i)
    S ≤ effectiveAnswer m p ∧ effectiveAnswer m p ≤ S + 3 / (2:ℝ)^(j+2) := by
  obtain ⟨h₁,h₂⟩ := (solution hm hp hp').2.2.2 j
  simp only [Finset.sum_range_sub, add_sub_cancel]
  exact ⟨sub_nonneg.mp h₁, (sub_le_iff_le_add'.mp h₂)⟩

end Lee

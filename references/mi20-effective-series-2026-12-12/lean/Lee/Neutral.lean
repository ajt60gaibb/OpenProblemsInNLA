import Lee.SpanBound
import Lee.ProjectionMax
import Lee.StopLoss
import Lee.BlockDet

/-!
The power constraint for neutral differences. Choose the top spectral
projection V at a threshold. The span W of the coordinate pieces of its
range has dimension at most m times the rank of V, contains V, and
has zero Q-trace. Thus W - V is a test projection of rank at most
(m-1) rank(V) on the opposite side of the spectrum.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Neutral
open Matrix Lee.Block
open scoped Matrix ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {p : ℝ}

def IsNeutral (m : ℕ) (Q : Matrix ι ι ℂ) : Prop :=
  ∃ E : Fin m → Matrix ι ι ℂ, (∀ i, (E i).IsHermitian) ∧
    (∀ i j, E i * E j = if i = j then E i else 0) ∧
    (∑ i, E i = 1) ∧ ∀ i, E i * Q * E i = 0

private theorem zero_trace (E : Fin m → Matrix ι ι ℂ) (Q W : Matrix ι ι ℂ)
    (ho : ∀ i j, E i * E j = if i = j then E i else 0) (hs : ∑ i, E i = 1)
    (hq : ∀ i, E i * Q * E i = 0) (hc : ∀ i, E i * W = W * E i) :
    (Q * W).trace = 0 := by
  calc
    _ = (Q * W * ∑ i, E i).trace := by rw [hs, Matrix.mul_one]
    _ = 0 := by
      rw [Finset.mul_sum, Matrix.trace_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hi : E i * E i = E i := by rw [ho, ite_eq_left rfl]
      calc
        _ = (Q * W * (E i * E i)).trace := by rw [hi]
        _ = (E i * (Q * W * E i)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = 0 := by
          rw [Matrix.mul_assoc Q, ← hc, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, hq, Matrix.zero_mul, Matrix.trace_zero]

theorem hinge {Q : Matrix ι ι ℂ} (hq : Q.IsHermitian) (hn : IsNeutral m Q)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ i, max (hq.eigenvalues i - ((m:ℝ)-1)*t) 0) ≤ ∑ i, max (-hq.eigenvalues i - t) 0 := by
  obtain ⟨E,he,ho,hs,h⟩ := hn
  obtain ⟨V,hv,hv2,hopt⟩ := proj_max Q hq (((m:ℝ)-1)*t)
  obtain ⟨W,hw,hw2,hwv,hsize,hc⟩ := span_bound E he ho hs V hv hv2
  have hvw : V * W = V := by
    simpa only [Matrix.conjTranspose_mul, hw.eq, hv.eq] using congrArg Matrix.conjTranspose hwv
  have hwv2 : (W-V)*(W-V) = W-V := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hw2, hwv, hvw, hv2, sub_self, sub_zero]
  have hdim : W.trace.re ≤ (m:ℝ) * V.trace.re := by
    rw [trace_rank W hw hw2, trace_rank V hv hv2]
    exact_mod_cast hsize
  rw [← hopt]
  refine le_trans ?_ (proj_le Q hq t _ (hw.sub hv) hwv2)
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, zero_trace E Q W ho hs h hc,
    Complex.sub_re, Complex.sub_re, Complex.zero_re]
  linarith [mul_le_mul_of_nonneg_left hdim ht]

theorem major (hm : 2 ≤ m) (hp : 1 < p) {Q : Matrix ι ι ℂ} (hq : Q.IsHermitian)
    (hn : IsNeutral m Q) :
    posTrace p Q ≤ ((m:ℝ)-1) ^ (p-1) * negTrace p Q := by
  rw [posTrace, negTrace, spectralSum_eq _ hq, spectralSum_eq _ hq]
  have h1 : (1:ℝ) < m := by exact_mod_cast hm
  exact powers _ (sub_pos.mpr h1) hp (hinge hq hn)

end Lee.Neutral

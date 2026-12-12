import Lee.TailBasic
import Lee.TailSchur

/-!
Comparison of spectral tails. The pencil is tested on two axes and one
half-line. Coefficients and thresholds may be arbitrary real numbers.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Block Matrix NLA.MI20 Lee.Cost
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- One-sided approximation of each spectral count, normalized by the original order. -/
def PencilLe (x y : Input) (d s : ℝ) : Prop :=
  ∀ a b t : ℝ, tail (x.pencil a b) (t + (|a| * d + 3*|b| * d^2)*s^2) / x.n ≤
    tail (y.pencil a b) t / y.n + 4*s^2

/-- Approximation by a single small pencil with positive semidefinite quadratic term.
The statement has no Schatten exponent, multiplier or trace power. -/
def PencilApproximation : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1/2 → ∀ (x : Input) (d : ℝ), x.radius d → 0 < x.n →
    ∃ y : Input, 0 < y.n ∧ y.n ≤ 2 * (10^6 * ⌈(1/s)^2⌉₊)^1000000 ∧
      y.radius (4*d) ∧ PencilLe x y d s ∧ PencilLe y x d s

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {x y : Input} {d s : ℝ}

def TailLe (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (n k : ℕ) (d s : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → tail A (t+12*s*d) / n ≤ tail B t / k + 12*s

private theorem cmp {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {a b t u v : ℝ}
    (h : PencilLe x y d s) (hs : 0 < s) (hs' : s ≤ 1)
    (hu : t + (|a| * d + 3*|b| * d^2)*s^2 ≤ u)
    (hla : tail A v ≤ tail (x.pencil a b) u) (hlb : tail (y.pencil a b) t ≤ tail B (v-12*s*d)) :
    tail A v / x.n ≤ tail B (v-12*s*d) / y.n + 12*s := by
  refine le_trans (div_le_div_of_nonneg_right
    (hla.trans (tail_anti (x.pencil_hermitian a b) hu)) (Nat.cast_nonneg _)) ?_
  refine (h a b t).trans (add_le_add (div_le_div_of_nonneg_right hlb (Nat.cast_nonneg _)) ?_)
  nlinarith

theorem PencilLe.q (h : PencilLe x y d s) (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1) :
    TailLe x.Q y.Q x.n y.n d s := by
  intro t _
  have h₁ : t + (|(1:ℝ)| * d + 3*|(0:ℝ)| * d^2)*s^2 ≤ t+12*s*d := by
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ 12*s by nlinarith) hd.le]
  have h₂ := cmp (A := x.Q) (B := y.Q) (v := t+12*s*d) h hs hs' h₁
    (by simp [Input.pencil]) (by simp [Input.pencil])
  simpa only [add_sub_cancel_right] using h₂

theorem PencilLe.neg_q (h : PencilLe x y d s) (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1) :
    TailLe (-x.Q) (-y.Q) x.n y.n d s := by
  intro t _
  have h₁ : t + (|(-1:ℝ)| * d + 3*|(0:ℝ)| * d^2)*s^2 ≤ t+12*s*d := by
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ 12*s by nlinarith) hd.le]
  have h₂ := cmp (A := -x.Q) (B := -y.Q) (v := t+12*s*d) h hs hs' h₁
    (by simp [Input.pencil]) (by simp [Input.pencil])
  simpa only [add_sub_cancel_right] using h₂

theorem PencilLe.z (h : PencilLe x y d s) (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1) :
    TailLe x.Z y.Z x.n y.n d s := by
  intro t ht
  have h₁ : t*t + (|(0:ℝ)| * d + 3*|(1:ℝ)| * d^2)*s^2 ≤ (t+12*s*d)*(t+12*s*d) := by
    norm_num
    nlinarith [show 0 ≤ t*s*d by positivity, show 0 ≤ d^2*s^2 by positivity]
  have h₂ := cmp (A := x.Z) (B := y.Z) (v := t+12*s*d) h hs hs' h₁
    (by simpa only [Input.pencil, zero_smul, one_smul, zero_add] using
      (tail_square x.hZ (show 0 ≤ t+12*s*d by positivity)).symm.le)
    (by simpa only [Input.pencil, zero_smul, one_smul, zero_add, add_sub_cancel_right] using
      (tail_square y.hZ ht).le)
  simpa only [add_sub_cancel_right] using h₂

/-- The order on the quadratic term lets both sides use a common coefficient
at the positive intermediate threshold. This includes the case t = 0. -/
theorem PencilLe.block
    (h : PencilLe x y d s) (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1) :
    TailLe (-linearize x.Q x.Z) (-linearize y.Q y.Z) x.n y.n d s := by
  intro t ht
  let r := t+6*s*d
  let v := t+12*s*d
  have hr : 0 < r := by unfold r; positivity
  have hrv : r ≤ v := by unfold r v; nlinarith
  have hr' : t ≤ r := by unfold r; nlinarith
  have hv := hr.trans_le hrv
  have h₁ : r + (|(-1:ℝ)| * d + 3*|r⁻¹| * d^2)*s^2 ≤ v := by
    rw [abs_neg, abs_one, one_mul, abs_of_pos (inv_pos.mpr hr), add_mul]
    have ha : d*s^2 ≤ s*d := by
      nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith) hd.le]
    have hb : 3*r⁻¹*d^2*s^2 ≤ s*d := by
      rw [show 3*r⁻¹*d^2*s^2 = (3*d^2*s^2)/r by ring, div_le_iff₀ hr]
      unfold r
      nlinarith [show 0 ≤ s*d*t by positivity, show 0 ≤ d^2*s^2 by positivity]
    unfold r v
    nlinarith
  have h₂ := cmp (A := -linearize x.Q x.Z) (B := -linearize y.Q y.Z)
    (v := v) h hs hs' h₁
    (by
      rw [tail_schur x hv]
      apply tail_mono (x.pencil_hermitian _ _) (x.pencil_hermitian _ _)
      apply Input.pencil_le
      simpa only [one_div] using one_div_le_one_div_of_le hr hrv)
    (by
      have h₃ : v-12*s*d ≤ r := by unfold v; simpa using hr'
      exact (tail_schur y hr).symm.le.trans (tail_anti (hermitian y.hQ y.Z).neg h₃))
  simpa only [v, add_sub_cancel_right] using h₂

end Lee.Cert

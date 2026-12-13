import Lee.Taper
import Lee.TaperSize

/-!
The four real quantities of a positive pair are its numerator, denominator,
and the two weighted traces of its difference. Only their three combinations
u, v and g are used in each scalar test.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Pair Lee.Block Matrix
open scoped Matrix ComplexOrder

def gap (m : ℕ) (p : ℝ) (P N : Multiset ℝ) : ℝ :=
  mass p (expand (m-1) P) - mass p N

structure Sample (m : ℕ) (p : ℝ) (n : ℕ) where
  P : Multiset ℝ
  N : Multiset ℝ
  u : ℝ
  v : ℝ
  data : Model p n P N u v

def Sample.g {m n : ℕ} {p : ℝ} (s : Sample m p n) := gap m p s.P s.N

def small (m : ℕ) (e : ℝ) : ℕ :=
  2 * (10^6 * Cost.pencilParameter m e)^1000000

theorem small_double (m : ℕ) (e : ℝ) : small m e + small m e = Cost.block m e := by
  unfold small Cost.block
  rw [← add_mul]

def traceGap (m : ℕ) (p : ℝ) {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  ((m:ℝ)-1) ^ (1-p) * posTrace p (X-Y) - negTrace p (X-Y)

theorem gap_eq {m k : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p)
    (X Y : Matrix (Fin k) (Fin k) ℂ) :
    gap m p (pos (X-Y)) (neg (X-Y)) = traceGap m p X Y := by
  have hp0 := zero_lt_one.trans hp
  rw [gap, mass_expand p (show 0 < m-1 by omega), mass_pos_eq hp0, mass_neg_eq hp0,
    Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one, traceGap]

end Lee.Cert

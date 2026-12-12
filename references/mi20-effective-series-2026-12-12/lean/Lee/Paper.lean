import Lee.BlockDet
import Lee.Sizes
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators

/-!
The proposed effective series. Its finite grid, matrix score and sampling
exponent are specified independently of the unrestricted optimum.
The last theorem has two explicit open hypotheses, unlike Lee.series_isLeast.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace Lee.Paper
open NLA.MI20 Lee.Block
open scoped Matrix ComplexOrder

/-- Symmetric matrices are encoded using one digit per unordered index pair. -/
abbrev Digits (n k : ℕ) := Sym2 (Fin n) → Fin (2*k+1)
abbrev Codes (n k : ℕ) := Digits n k × Digits n k

def tests (n k : ℕ) : Finset (Codes n k) := Finset.univ

theorem tests_card (n k : ℕ) : (tests n k).card = (2*k+1)^(n*(n+1)) := by
  have hh : (n+1).choose 2 + (n+1).choose 2 = n*(n+1) := by
    have hh := Nat.choose_succ_right_eq (n+1) 1
    rw [Nat.choose_one_right, Nat.add_sub_cancel] at hh
    simpa only [Nat.reduceAdd, mul_two, mul_comm (n+1) n] using hh
  unfold tests Codes Digits
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Sym2.card, Fintype.card_fin, ← pow_add, hh]

variable {m n k : ℕ} {p : ℝ}

def decode (a : Digits n k) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((((a s(i,j)).val : ℝ) - k) / k : ℝ)

theorem decode_hermitian (a : Digits n k) : (decode a).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp [decode, Sym2.eq_swap (a:=j) (b:=i)]

/-- Exactly the positive part of the second Hermitian grid matrix. -/
def positive (a : Digits n k) : Matrix (Fin n) (Fin n) ℂ :=
  spectralFun (decode_hermitian a) (fun x => ((max x 0 : ℝ) : ℂ))

theorem positive_psd (a : Digits n k) : (positive a).PosSemidef :=
  NLA.MI20.Internal.spectralFun_posSemidef (decode_hermitian a) (fun x => max x 0)
    (fun _ => le_max_right _ _)

/-- The scalar part of the constraint is applied after summing the traces. -/
def penalty (m : ℕ) (p : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  max (((m:ℝ) - 1) ^ (1-p) * posTrace p Q - negTrace p Q) 0

def testRatio (m : ℕ) (p : ℝ) (a : Codes n k) : ℝ :=
  posTrace p (decode a.2) /
    (negTrace p (linearize (decode a.1) (positive a.2)) + penalty m p (decode a.1))

theorem posTrace_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) : 0 ≤ posTrace p A := by
  rw [posTrace, spectralSum_eq _ ha]
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_right _ _) _

theorem negTrace_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) : 0 ≤ negTrace p A := by
  rw [negTrace, spectralSum_eq _ ha]
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_right _ _) _

theorem testRatio_nonneg (m : ℕ) (p : ℝ) (a : Codes n k) : 0 ≤ testRatio m p a :=
  div_nonneg (posTrace_nonneg p (decode_hermitian a.2))
    (add_nonneg (negTrace_nonneg p (hermitian (decode_hermitian a.1) (positive a.2)))
      (le_max_right _ _))

/-- The extra zeroth term is harmless in the telescoping series. -/
def paperTerm (m : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  gridMoment (tests (order m j) (mesh m j)) (testRatio m p) (power m j)

/-- Upper estimate required from the trace reduction and block optimization. -/
def GridUpper (m : ℕ) (p : ℝ) : Prop :=
  ∀ j (a : Codes (order m j) (mesh m j)), testRatio m p a ≤ sharp m p ^ p

/-- Effective approximation from below, including control over untested orders. -/
def GridLower (m : ℕ) (p : ℝ) : Prop :=
  ∀ j, ∃ a : Codes (order m j) (mesh m j),
    sharp m p ^ p - testRatio m p a ≤ 2 * gridTol j

/-- Conditional only. In particular neither grid estimate is declared as an axiom. -/
theorem effective_of_grid (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (upper : GridUpper m p) (lower : GridLower m p) :
    let u := paperTerm m p
    (∀ j, 0 ≤ sharp m p ^ p - u j ∧ sharp m p ^ p - u j ≤ 3 * gridTol j) ∧
    HasSum (fun j => u (j+1) - u j) (sharp m p ^ p - u 0) ∧
    Summable (fun j => |u (j+1) - u j|) ∧
    sharp m p = (u 0 + ∑' j, (u (j+1) - u j)) ^ (1/p) := by
  apply reduction hm hp hp' (fun j => tests (order m j) (mesh m j))
    (fun _ => testRatio m p)
  · exact fun _ => (tests_card _ _).le
  · exact fun j a _ => ⟨testRatio_nonneg _ _ a, upper j a⟩
  · intro j
    obtain ⟨a,ha⟩ := lower j
    exact ⟨a,Finset.mem_univ _,ha⟩

end Lee.Paper

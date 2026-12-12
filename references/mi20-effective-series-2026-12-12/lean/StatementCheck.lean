import Lee

/-!
A short transcription of MI-20 and the proposed formula, using only
the original NLA norm and modulus in the definitions. The final theorem
checks that the literal expression matches the proved result.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
noncomputable section
namespace CheckMI20
open NLA.MI20

abbrev Matrices (m n : ℕ) := Fin m → Matrix (Fin n) (Fin n) ℂ

def quotient {m n : ℕ} (p : ℝ) (A : Matrices m n) :=
  schattenNorm p (∑ i, A i) / schattenNorm p (∑ i, matrixAbs (A i))

def target (m : ℕ) (p : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (A : Matrices m n),
    (∑ i, matrixAbs (A i)) ≠ 0 ∧ x = quotient p A}

abbrev Code (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1)

def coord {k : ℕ} (c : Code k) : ℝ :=
  ((c.1.val:ℝ) - c.2.1.val) / ((c.2.2.val + 1 : ℕ) : ℝ)

/-- The j-th finite sum. Only m, p and j are inputs. -/
def term (m : ℕ) (p : ℝ) (j : ℕ) : ℝ := by
  classical
  let ε := ((2:ℝ)^(j+2))⁻¹
  let n := ⌈Real.exp (10^12 * (m:ℝ)^2 / ε)⌉₊ + 2
  let k := ⌈2 * (m:ℝ) * n^2 * (1+2*m) / ε⌉₊
  let D := ⌈(m:ℝ) * ((6*m*n^2 : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ) / ε⌉₊
  let decode : (Fin m → Fin n → Fin n → Code k × Code k) → Matrices m n :=
    fun a i => Matrix.of fun r c =>
      (coord (a i r c).1 : ℂ) + (coord (a i r c).2 : ℂ) * Complex.I
  let G := Finset.univ.image decode
  exact ((∑ A ∈ G, quotient p A ^ D) / G.card) ^ (D:ℝ)⁻¹

def value (m : ℕ) (p : ℝ) :=
  term m p 0 + ∑' j, (term m p (j+1) - term m p j)

/-- Direct verification of the statement. There are no rewriting lemmas here. -/
theorem check {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    target m p = value m p ∧
    IsLeast {c : ℝ | ∀ {n : ℕ} (A : Matrices m n),
      schattenNorm p (∑ i, A i) ≤ c * schattenNorm p (∑ i, matrixAbs (A i))}
      (value m p) ∧
    Summable (fun j => |term m p (j+1) - term m p j|) ∧
    ∀ j : ℕ, 0 ≤ value m p - term m p j ∧
      value m p - term m p j ≤ 3 / (2:ℝ)^(j+2) :=
  Lee.solution hm hp hp'

#print axioms CheckMI20.check
end CheckMI20

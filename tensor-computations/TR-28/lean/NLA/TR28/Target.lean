import Mathlib

/-! Ordered tensor coordinates, arbitrary restrictions, and the original entropy target. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- The number of original modes of a Dicke tensor. -/
def modeCount {n : ℕ} (d : Fin n → ℕ) : ℕ := ∑ a, d a

/-- A coordinate selects a basis index independently in every original mode. -/
abbrev TensorIndex (k : ℕ) (A : Type*) := Fin k → A

/-- Each grouped mode of the N-th power has the words of length N as its basis. -/
abbrev Word (n N : ℕ) := Fin N → Fin n

/-- The Dicke coefficient in the standard ordered tensor basis. -/
def dicke {n : ℕ} (d : Fin n → ℕ) (x : TensorIndex (modeCount d) (Fin n)) : ℂ :=
  if ∀ a, (Finset.univ.filter fun i => x i = a).card = d a then 1 else 0

/-- Coefficients multiply over copies while the original modes remain separate. -/
def dickePower {n : ℕ} (d : Fin n → ℕ) (N : ℕ)
    (x : TensorIndex (modeCount d) (Word n N)) : ℂ :=
  ∏ j, dicke d (fun i => x i j)

/-- The coefficient of the unit diagonal tensor with q labels. -/
def diagonal (k q : ℕ) (y : TensorIndex k (Fin q)) : ℂ :=
  ∑ a : Fin q, ∏ i, if y i = a then 1 else 0

/-- The coefficient after independently applying the indicated matrices in each mode. -/
def mapCoefficients {k : ℕ} {A B : Type*} [Fintype A]
    (T : TensorIndex k A → ℂ) (L : Fin k → Matrix B A ℂ)
    (y : TensorIndex k B) : ℂ :=
  ∑ x, T x * ∏ i, L i (y i) (x i)

/-- An admissible restriction uses one arbitrary complex linear map per grouped mode. -/
def CanRestrict {n : ℕ} (d : Fin n → ℕ) (N q : ℕ) : Prop :=
  ∃ L : Fin (modeCount d) → Matrix (Fin q) (Word n N) ℂ,
    ∀ y, mapCoefficients (dickePower d N) L y = diagonal (modeCount d) q y

/-- The subrank of the grouped power, with its maximum property required by Target. -/
def subrank {n : ℕ} (d : Fin n → ℕ) (N : ℕ) : ℕ :=
  sSup {q | CanRestrict d N q}

/-- Base-two Shannon entropy of the given multiplicity proportions. -/
def binaryEntropy {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  -∑ a, let p : ℝ := (d a : ℝ) / (modeCount d : ℝ)
        p * Real.logb 2 p

/-- The complete original subrank limit for every positive multiplicity tuple. -/
def Target : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin n → ℕ, (∀ a, 0 < d a) →
    (∀ N : ℕ, 0 < N → IsGreatest {q | CanRestrict d N q} (subrank d N)) ∧
    Filter.Tendsto (fun m : ℕ => (subrank d (m + 1) : ℝ) ^ ((1 : ℝ) / (m + 1 : ℕ)))
      Filter.atTop (nhds ((2 : ℝ) ^ binaryEntropy d))

end NLA.TR28

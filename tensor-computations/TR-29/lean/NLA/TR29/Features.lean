import NLA.TR29.Chart

/-! The basic and coordinate-specific families of rational moment features. -/

noncomputable section

namespace NLA.TR29

/-- The second-basis choices in every coordinate. -/
abbrev Bits (k : ℕ) := Fin k → Fin 2

/-- The coordinate set complementary to the distinguished coordinate. -/
abbrev Other {k : ℕ} (i : Fin k) := {j : Fin k // j ≠ i}

/-- The second-basis choices in all but one coordinate. -/
abbrev OtherBits {k : ℕ} (i : Fin k) := Other i → Fin 2

/-- Insert one designated exponent among the other binary exponents. -/
def extraExponent {k : ℕ} (i : Fin k) (s : ℕ) (u : OtherBits i) (j : Fin k) : ℕ :=
  if h : j = i then s else (u ⟨j, h⟩ : ℕ)

/-- The basic exponents are zero or one. -/
def basicFeature {k r : ℕ} (t : Fin k → ℂ) (z : Fin r → Fin k → ℂ)
    (u : Bits k) : Fin r → ℂ :=
  chartFeature t z (fun i => u i) (fun _ => 1)

/-- A distinguished exponent uses its own power also in the denominator. -/
def extraFeature {k r : ℕ} (t : Fin k → ℂ) (z : Fin r → Fin k → ℂ)
    (i : Fin k) (s : ℕ) (u : OtherBits i) : Fin r → ℂ :=
  chartFeature t z (extraExponent i s u) (fun j => if j = i then s else 1)

theorem basicGram_eq {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ i, 2 ≤ d i)
    (hm : MomentRule d γ w z) (ht : ∀ i l, t i + z l i ≠ 0) :
    evaluationGram (chartWeights d t w z) (basicFeature t z) =
      productMatrix (fun i => localGram (d i) (γ i) (t i)) := by
  ext u v
  unfold evaluationGram basicFeature productMatrix localGram
  exact pair_chart_polynomial (fun i => by have := hd i; omega) hm ht
    (fun i => u i) (fun _ => 1) (fun i => v i) (fun _ => 1)
    hd (fun i => by have hi := hd i; have hu := (u i).isLt; have hv := (v i).isLt; omega)

theorem pair_chart_zero {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ i, 0 < d i)
    (hm : MomentRule d γ w z) (ht : ∀ i l, t i + z l i ≠ 0)
    (a₁ b₁ a₂ b₂ : Fin k → ℕ) (hb : ∀ i, b₁ i + b₂ i ≤ d i)
    (hab : ∀ i, a₁ i + a₂ i ≤ b₁ i + b₂ i) (i : Fin k) (hi : 2 ≤ a₁ i + a₂ i) :
    (∑ l, chartWeights d t w z l * chartFeature t z a₁ b₁ l * chartFeature t z a₂ b₂ l) = 0 := by
  rw [pair_chart_polynomial hd hm ht a₁ b₁ a₂ b₂ hb (fun j => by have := hb j; have := hab j; omega)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (chartFunctional_eq_zero _ _ _ _ _ hi)

private theorem extraExponent_le {k : ℕ} (i : Fin k) (s : ℕ) (u : OtherBits i) (j : Fin k) :
    extraExponent i s u j ≤ if j = i then s else 1 := by
  by_cases h : j = i
  · simp [extraExponent, h]
  · simpa [extraExponent, h] using Nat.le_of_lt_succ (u ⟨j, h⟩).isLt

/-- A basic feature pairs to zero with every added feature. -/
theorem pair_extra_basic_zero {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ i, 2 ≤ d i)
    (hm : MomentRule d γ w z) (ht : ∀ i l, t i + z l i ≠ 0)
    (i : Fin k) (s : ℕ) (hs : 2 ≤ s) (hsd : s < d i)
    (u : OtherBits i) (v : Bits k) :
    (∑ l, chartWeights d t w z l * extraFeature t z i s u l * basicFeature t z v l) = 0 := by
  refine pair_chart_zero (fun i => by have := hd i; omega) hm ht _ _ _ _ ?_ ?_ i ?_
  · intro j
    by_cases h : j = i
    · subst j
      simpa using hsd
    · simpa [h] using hd j
  · intro j
    exact Nat.add_le_add (extraExponent_le i s u j) (Nat.le_of_lt_succ (v j).isLt)
  · simpa [extraExponent] using (Nat.le_add_right_of_le hs : 2 ≤ s + (v i : ℕ))

/-- Different added blocks pair to zero. -/
theorem pair_extra_extra_zero {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ i, 2 ≤ d i)
    (hm : MomentRule d γ w z) (ht : ∀ i l, t i + z l i ≠ 0)
    (i j : Fin k) (hij : i ≠ j) (s s' : ℕ) (hs : 2 ≤ s) (hsd : s < d i) (hsd' : s' < d j)
    (u : OtherBits i) (v : OtherBits j) :
    (∑ l, chartWeights d t w z l * extraFeature t z i s u l * extraFeature t z j s' v l) = 0 := by
  refine pair_chart_zero (fun i => by have := hd i; omega) hm ht _ _ _ _ ?_ ?_ i ?_
  · intro m
    by_cases hi : m = i
    · subst m
      simpa [hij] using hsd
    by_cases hj : m = j
    · subst m
      simpa [Ne.symm hij, Nat.add_comm] using hsd'
    · simpa [hi, hj] using hd m
  · intro m
    exact Nat.add_le_add (extraExponent_le i s u m) (extraExponent_le j s' v m)
  · simpa [extraExponent, hij] using (Nat.le_add_right_of_le hs : 2 ≤ s + (v ⟨i, hij⟩ : ℕ))

/-- Polynomial entries before the anti-diagonal of an added block vanish. -/
theorem pair_extra_same_zero {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ i, 2 ≤ d i)
    (hm : MomentRule d γ w z) (ht : ∀ i l, t i + z l i ≠ 0)
    (i : Fin k) (s s' : ℕ) (hs : 2 ≤ s) (hss : s + s' ≤ d i) (u v : OtherBits i) :
    (∑ l, chartWeights d t w z l * extraFeature t z i s u l * extraFeature t z i s' v l) = 0 := by
  refine pair_chart_zero (fun i => by have := hd i; omega) hm ht _ _ _ _ ?_ ?_ i ?_
  · intro j
    by_cases h : j = i
    · subst j
      simpa using hss
    · simpa [h] using hd j
  · intro j
    exact Nat.add_le_add (extraExponent_le i s u j) (extraExponent_le i s' v j)
  · simpa [extraExponent] using (Nat.le_add_right_of_le hs : 2 ≤ s + s')

end NLA.TR29

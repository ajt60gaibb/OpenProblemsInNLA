import Lee.Localize

/-! Hermitian realization of a monic polynomial with simple real roots in
every finite direction, with linear growth at infinity. -/
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Lee.Cert

def HermitianRepresentation : Prop :=
  ∀ n : ℕ, 0 < n → ∀ P : Polynomial (Polynomial ℂ), P.Monic → P.natDegree = n →
    (∀ t : ℝ, ∃ r : Fin n → ℝ, Function.Injective r ∧
      (∀ i, |r i| ≤ 4 * Real.sqrt (1 + t^2)) ∧
      P.map (Polynomial.evalRingHom (t : ℂ)) = ∏ i, (Polynomial.X - Polynomial.C (r i : ℂ))) →
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      ∀ t : ℝ, (t • A + B).charpoly = P.map (Polynomial.evalRingHom (t : ℂ))

end Lee.Cert

namespace Lee.HV

def ev {n : ℕ} (z : ℂ) : Matrix (Fin n) (Fin n) (Polynomial ℂ) →+* Matrix (Fin n) (Fin n) ℂ :=
  (Polynomial.evalRingHom z).mapMatrix

theorem ev_apply {n : ℕ} (z : ℂ) (A : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (i j : Fin n) :
    ev z A i j = (A i j).eval z := rfl

theorem ev_det {n : ℕ} (z : ℂ) (A : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    (ev z A).det = A.det.eval z :=
  ((Polynomial.evalRingHom z).map_det A).symm

def ScalarFactor : Prop :=
  ∀ g : Polynomial ℂ, (∀ t : ℝ, 0 < g.eval (t:ℂ)) →
    ∃ f : Polynomial ℂ, ∀ t : ℝ, star (f.eval (t:ℂ)) * f.eval (t:ℂ) = g.eval (t:ℂ)

theorem poly_ext {g h : Polynomial ℂ} (he : ∀ t : ℝ, g.eval (t:ℂ) = h.eval (t:ℂ)) :
    g = h := by
  by_contra hn
  have hh : g - h ≠ 0 := sub_ne_zero.mpr hn
  have hsub : Set.range ((↑) : ℝ → ℂ) ⊆ ((g-h).roots.toFinset : Set ℂ) := by
    rintro _ ⟨t,rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hh]
    exact show (g-h).eval (t:ℂ) = 0 by rw [eval_sub, he t, sub_self]
  exact (Set.infinite_range_of_injective Complex.ofReal_injective) (Set.Finite.subset
    (Finset.finite_toSet _) hsub)

end Lee.HV

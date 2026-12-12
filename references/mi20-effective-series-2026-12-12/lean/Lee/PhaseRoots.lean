import Lee.PhaseDef
import Lee.HVDefs
import Mathlib.Algebra.Polynomial.Splits

/-!
A full set of distinct zeros forces the degree and gives a monic
factorization after division by the constant top coefficient.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Real Polynomial Lee.Cert
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

theorem roots_full {P : Polynomial ℂ} (hp : P ≠ 0) (hd : P.natDegree ≤ n)
    {r : Fin n → ℝ} (hi : Function.Injective r) (hz : ∀ i, P.eval (r i : ℂ) = 0) :
    P.natDegree = n ∧ P.roots = Finset.univ.val.map (fun i => (r i : ℂ)) := by
  let e : Fin n ↪ ℂ := ⟨fun i => (r i : ℂ), Complex.ofReal_injective.comp hi⟩
  let F := Finset.univ.map e
  have he : F.val ≤ P.roots := by
    refine (Multiset.le_iff_subset F.nodup).mpr ?_
    intro z h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (show z ∈ F from h)
    exact (Polynomial.mem_roots hp).mpr (hz i)
  have hc : F.val.card = n := by simp [F]
  have hr := Polynomial.card_roots' P
  have he' := Multiset.card_le_card he
  refine ⟨by omega, ?_⟩
  exact (Multiset.eq_of_le_of_card_le he (by omega)).symm

theorem product_full {P : Polynomial ℂ} (hp : P.Monic) (hd : P.natDegree ≤ n)
    {r : Fin n → ℝ} (hi : Function.Injective r) (hz : ∀ i, P.eval (r i : ℂ) = 0) :
    P = ∏ i, (Polynomial.X - Polynomial.C (r i : ℂ)) := by
  obtain ⟨hn,hr⟩ := roots_full hp.ne_zero hd hi hz
  have hs : P.Splits := splits_iff_card_roots.mpr (by simp [hr, hn])
  rw [hs.eq_prod_roots_of_monic hp, hr, Multiset.map_map]
  rfl

abbrev Poly := Polynomial (Polynomial ℂ)
def specialize (P : Poly) (t : ℝ) : Polynomial ℂ :=
  P.map (Polynomial.evalRingHom (t:ℂ))

theorem normalize (hV : HermitianRepresentation) (hn : 0 < n)
    {P : Poly} (hd : P.natDegree ≤ n) (hl : ∃ c : ℂ, P.coeff n = Polynomial.C c)
    (hp : specialize P 0 ≠ 0)
    (h : ∀ t : ℝ, ∃ r : Fin n → ℝ, Function.Injective r ∧
      (∀ i, |r i| ≤ 4 * Real.sqrt (1 + t^2)) ∧
      ∀ i, (specialize P t).eval (r i : ℂ) = 0) :
    ∃ A B : Mat n, A.IsHermitian ∧ B.IsHermitian ∧
      ∀ t z : ℝ, (specialize P t).eval (z:ℂ) = 0 →
        (t • A + B).charpoly.eval (z:ℂ) = 0 := by
  obtain ⟨r,hi,_,hz⟩ := h 0
  have he := (roots_full hp (Polynomial.natDegree_map_le.trans hd) hi hz).1
  obtain ⟨c,hc⟩ := hl
  have hc0 : c ≠ 0 := by
    have hu := Polynomial.leadingCoeff_ne_zero.mpr hp
    rw [Polynomial.leadingCoeff, he, specialize, coeff_map, hc] at hu
    change Polynomial.eval (0:ℂ) (Polynomial.C c) ≠ 0 at hu
    rwa [Polynomial.eval_C] at hu
  let Q : Poly := Polynomial.C (Polynomial.C c⁻¹) * P
  have hQ : Q.coeff n = 1 := by
    rw [show Q = _ from rfl, coeff_C_mul, hc, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  have hQd : Q.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hd
  have hQm := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hQd hQ
  have hQn := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hQd (hQ ▸ one_ne_zero)
  have hz' : ∀ t z : ℝ, (specialize P t).eval (z:ℂ) = 0 →
      (specialize Q t).eval (z:ℂ) = 0 := by
    intro t z ht
    unfold specialize at ht ⊢
    rw [show Q = _ from rfl, Polynomial.map_mul, eval_mul, ht, mul_zero]
  have hs (t : ℝ) : ∃ r : Fin n → ℝ, Function.Injective r ∧
      (∀ i, |r i| ≤ 4 * Real.sqrt (1 + t^2)) ∧
      specialize Q t = ∏ i, (Polynomial.X - Polynomial.C (r i : ℂ)) := by
    obtain ⟨s,hsi,hsb,hse⟩ := h t
    exact ⟨s,hsi,hsb,product_full (hQm.map _) (Polynomial.natDegree_map_le.trans hQd)
      hsi (fun i => hz' _ _ (hse i))⟩
  obtain ⟨A,B,ha,hb,hrep⟩ := hV n hn Q hQm hQn hs
  refine ⟨A,B,ha,hb,fun t z htz => ?_⟩
  rw [hrep t]
  exact hz' t z htz

end Lee.Phase

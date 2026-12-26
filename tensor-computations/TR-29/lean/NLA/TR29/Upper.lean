import NLA.TR29.Coefficients
import NLA.TR29.Lattice

/-! The finite-character decomposition gives the exact claimed number of terms.
The exponent lattice argument is due to Wenqi Zhu and Ping Nie. -/

noncomputable section

namespace NLA.TR29

private theorem characterSum {A ι : Type*} [AddCommGroup A] [DecidableEq ι]
    (χ : AddChar A ℂ) (S : Finset ι) (f : ι → A) :
    χ (∑ i ∈ S, f i) = ∏ i ∈ S, χ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi, χ.map_add_eq_mul, ih]

private theorem blockTarget {k : ℕ} (e : Fin k → ℕ) :
    wCoefficient e = if (∀ i, e i = 1) then 1 else 0 := by
  classical
  unfold wCoefficient
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem weighted_upper {k : ℕ} (hk : 0 < k) (δ : Fin k → ℕ) :
    HasWeightedDecomposition (fun i => δ i + 2) (latticeCount δ) := by
  classical
  let P := exponentLattice δ
  let A := (Fin k → ℤ) ⧸ P
  let q : (Fin k → ℤ) →ₗ[ℤ] A := P.mkQ
  let base (i : Fin k) : A := q (Pi.single i 1)
  let a₀ : Fin k → ℤ := fun i => (δ i : ℤ) + 1
  have hpos : 0 < latticeCount δ := by unfold latticeCount; positivity
  let _ : Finite A := Nat.finite_of_card_ne_zero (lattice_card hk δ ▸ hpos.ne')
  let _ : Fintype A := Fintype.ofFinite A
  have hcard : Fintype.card A = latticeCount δ := by
    rw [← Nat.card_eq_fintype_card]
    exact lattice_card hk δ
  let enum : Fin (latticeCount δ) ≃ AddChar A ℂ :=
    (Fintype.equivFinOfCardEq ((AddChar.card_eq : Fintype.card (AddChar A ℂ) = Fintype.card A).trans hcard)).symm
  refine ⟨fun l => (↑(latticeCount δ) : ℂ)⁻¹ * enum l (q (-a₀)),
    fun l i => enum l (base i), fun _ _ => 1, fun e he => ?_⟩
  let p (i : Fin k) : ℕ := δ i + 2 - e i
  let pℤ : Fin k → ℤ := fun i => (p i : ℤ)
  have hsum : (∑ i, p i • base i) = q pℤ := by
    have hext : (∑ i, p i • (Pi.single i (1 : ℤ))) = pℤ := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply, pℤ, nsmul_eq_mul]
    rw [← hext, map_sum]
    simp only [map_nsmul, base]
  have hzero : q (pℤ - a₀) = 0 ↔ ∀ i, e i = 1 := by
    have hcoordinate (i : Fin k) : (pℤ - a₀) i = 1 - (e i : ℤ) := by
      change ((δ i + 2 - e i : ℕ) : ℤ) - ((δ i : ℤ) + 1) = _
      rw [Int.ofNat_sub (he i)]
      push_cast
      ring
    constructor
    · intro h i
      have hm : pℤ - a₀ ∈ exponentLattice δ := Submodule.Quotient.mk_eq_zero _ |>.mp h
      have hlo (j : Fin k) : -(δ j : ℤ) - 1 ≤ (pℤ - a₀) j := by
        rw [hcoordinate]
        have hj : (e j : ℤ) ≤ (δ j : ℤ) + 2 := by exact_mod_cast he j
        omega
      have hhi (j : Fin k) : (pℤ - a₀) j ≤ 1 := by
        rw [hcoordinate]
        have hj : 0 ≤ (e j : ℤ) := by positivity
        omega
      have hbox := box_avoidance δ (pℤ - a₀) hm hlo hhi
      have hi := congrFun hbox i
      rw [hcoordinate] at hi
      change 1 - (e i : ℤ) = 0 at hi
      omega
    · intro h
      have heq : pℤ - a₀ = 0 := by
        ext i
        rw [hcoordinate, h i]
        simp
      rw [heq, map_zero]
  have hchange (l : Fin (latticeCount δ)) :
      ((↑(latticeCount δ) : ℂ)⁻¹ * enum l (q (-a₀))) *
        powerCoefficient (fun i => δ i + 2) (fun i => enum l (base i)) (fun _ => 1) e =
        (↑(latticeCount δ) : ℂ)⁻¹ * enum l (q (pℤ - a₀)) := by
    simp only [powerCoefficient, one_pow, mul_one]
    change (_ * _) * (∏ i, (enum l) (base i) ^ p i) = _
    simp_rw [← AddChar.map_nsmul_eq_pow]
    rw [← characterSum, hsum, mul_assoc, ← AddChar.map_add_eq_mul, ← map_add]
    congr 3
  simp_rw [hchange]
  have hreindex := enum.sum_comp (fun χ : AddChar A ℂ => χ (q (pℤ - a₀)))
  rw [← Finset.mul_sum, hreindex, AddChar.sum_apply_eq_ite, hcard, blockTarget]
  by_cases heq : ∀ i, e i = 1
  · rw [if_pos heq, if_pos (hzero.mpr heq)]
    exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')).symm
  · rw [if_neg heq, if_neg (mt hzero.mp heq), mul_zero]

/-- An exact unweighted decomposition with the published number of terms. -/
theorem rank_upper {k : ℕ} (hk : 0 < k) (d : Fin k → ℕ) (hd : ∀ i, 2 ≤ d i) :
    HasDecomposition d (termCount d) := by
  let δ (i : Fin k) := d i - 2
  have hd' : (fun i => δ i + 2) = d := funext (fun i => Nat.sub_add_cancel (hd i))
  have hsum : (∑ i, d i) = (∑ i, δ i) + 2 * k := by
    nth_rw 1 [← hd']
    simp [Finset.sum_add_distrib, Nat.mul_comm]
  have hN : latticeCount δ = termCount d := by
    unfold latticeCount termCount
    rw [hsum]
    congr 1
    omega
  obtain h := weighted_upper hk δ
  rw [hd', hN] at h
  exact h.toUnweighted ⟨0, hk⟩ (lt_of_lt_of_le (by decide) (hd ⟨0, hk⟩))

end NLA.TR29

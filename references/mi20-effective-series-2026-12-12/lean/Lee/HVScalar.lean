import Lee.HVDefs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Scalar spectral factorization on the real axis. Strict positivity excludes
real roots. Complex roots occur in conjugate pairs with equal multiplicity,
so a recursive division by the two linear factors yields a squared modulus. -/
set_option autoImplicit false
noncomputable section
namespace Lee.HV
open Polynomial
open scoped ComplexOrder ComplexConjugate

private theorem root_pair {g : ℂ[X]} (hg : ∀ t : ℝ, 0 < g.eval (t:ℂ)) {z : ℂ}
    (hz : g.IsRoot z) : ∃ q : ℂ[X], g = (X-C z) * ((X-C (conj z)) * q) := by
  have hn : conj z ≠ z := by
    intro he
    obtain ⟨t, rfl⟩ := Complex.conj_eq_iff_real.mp he
    exact (hg t).ne' hz
  have hc : g.map (starRingEnd ℂ) = g := by
    apply poly_ext
    intro t
    have h := Polynomial.eval_map_apply (p:=g) (starRingEnd ℂ) (t:ℂ)
    rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (hg t)).2.symm] at h
    exact h
  have hz' : g.eval (conj z) = 0 := by
    have h := Polynomial.eval_map_apply (p:=g) (starRingEnd ℂ) z
    rw [hc, show g.eval z = 0 from hz, map_zero] at h
    exact h
  obtain ⟨k,hk⟩ := dvd_iff_isRoot.mpr hz
  rw [hk, eval_mul, eval_sub, eval_X, eval_C] at hz'
  have hk' : k.IsRoot (conj z) := (mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hn)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hk'
  exact ⟨q, by rw [hk,hq]⟩

private theorem factor_pos {z : ℂ} {q : ℂ[X]}
    (hg : ∀ t : ℝ, 0 < ((X-C z) * ((X-C (conj z)) * q)).eval (t:ℂ)) :
    ∀ t : ℝ, 0 < q.eval (t:ℂ) := by
  intro t
  have h := hg t
  have hc : (t:ℂ) - conj z = conj ((t:ℂ) - z) := by rw [map_sub, Complex.conj_ofReal]
  simp only [eval_mul, eval_sub, eval_X, eval_C, hc, ← mul_assoc, Complex.mul_conj] at h
  have hn : 0 < Complex.normSq ((t:ℂ) - z) := by
    apply Complex.normSq_pos.mpr
    intro he
    simp [he] at h
  rw [show q.eval (t:ℂ) =
      (Complex.normSq ((t:ℂ) - z) * q.eval (t:ℂ)) / (Complex.normSq ((t:ℂ) - z) : ℂ)
      from (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')).symm]
  exact div_pos h (Complex.zero_lt_real.mpr hn)

theorem scalarFactor : ScalarFactor := by
  intro g hg
  generalize he : g.natDegree = n
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases hn : n = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (he.trans hn)
      have hc : 0 < c := by simpa using hg 0
      have hre := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
        (Complex.pos_iff.mp hc).2.symm)
      refine ⟨C (Real.sqrt c.re : ℂ), fun t => ?_⟩
      rw [eval_C, eval_C, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Complex.pos_iff.mp hc).1.le, hre]
    · have hdeg := Polynomial.natDegree_pos_iff_degree_pos.mp
        (show 0 < g.natDegree by rw [he]; omega)
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_root g hdeg.ne'
      obtain ⟨q,hq⟩ := root_pair hg hz
      have hq' := factor_pos (z:=z) (q:=q) (by rwa [← hq])
      have hq₀ : q ≠ 0 := by
        intro h
        simpa [h] using hq' 0
      have hlt : q.natDegree < n := by
        rw [hq, natDegree_mul (X_sub_C_ne_zero z) (mul_ne_zero (X_sub_C_ne_zero _) hq₀),
          natDegree_mul (X_sub_C_ne_zero _) hq₀, natDegree_X_sub_C, natDegree_X_sub_C] at he
        omega
      obtain ⟨f,hf⟩ := ih _ hlt q hq' rfl
      refine ⟨(X-C z)*f, fun t => ?_⟩
      rw [hq]
      simp only [eval_mul, eval_sub, eval_X, eval_C, ← hf t, Complex.star_def, map_mul,
        map_sub, Complex.conj_ofReal]
      ring

/-- A polynomial without zeros on the closed upper half-plane has no
common nonconstant factor with its coefficientwise conjugate. -/
theorem stable_coprime {p : Polynomial ℂ} (h : ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0) :
    IsCoprime p (p.map (starRingEnd ℂ)) := by
  apply IsRelPrime.isCoprime
  intro d h₁ h₂
  by_contra hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root d (mt Polynomial.isUnit_iff_degree_eq_zero.mpr hd)
  rcases le_total 0 z.im with h₀|h₀
  · exact h z h₀ (hz.dvd h₁)
  · have hc : (p.map (starRingEnd ℂ)).eval z = 0 := hz.dvd h₂
    have he := Polynomial.eval_map_apply (p:=p) (starRingEnd ℂ) (conj z)
    rw [starRingEnd_self_apply, hc] at he
    exact h (conj z) (by rw [Complex.conj_im]; exact neg_nonneg.mpr h₀)
      ((map_eq_zero_iff _ (starRingEnd ℂ).injective).mp he.symm)

end Lee.HV

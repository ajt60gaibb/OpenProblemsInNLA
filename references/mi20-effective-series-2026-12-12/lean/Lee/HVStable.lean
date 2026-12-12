import Lee.HVPeel

/-! Move the zeros of a polynomial spectral factor into the open lower
half-plane. The descent counts the roots in the upper half-plane with
multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace Lee.HV
open Matrix Polynomial
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

def upstairs (f : Polynomial ℂ) : ℕ := (f.roots.filter (fun z => 0 < z.im)).card

theorem upstairs_decrease {f g : Polynomial ℂ} {c w : ℂ} (hw : 0 < w.im)
    (hf : f ≠ 0) (hc : c ≠ 0)
    (he : (X - C w)*g = C c * (X - C (star w)) * f) :
    upstairs g < upstairs f := by
  have hn := mul_ne_zero (Polynomial.X_sub_C_ne_zero (star w)) hf
  have h₀ : (X - C w)*g ≠ 0 := by
    rw [he, mul_assoc]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hn
  have hh := congrArg Polynomial.roots he
  rw [Polynomial.roots_mul h₀, mul_assoc, Polynomial.roots_C_mul _ hc,
    Polynomial.roots_mul hn, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hh
  have h₁ := congrArg (fun s : Multiset ℂ => (s.filter (fun z => 0 < z.im)).card) hh
  have hw' : ¬ 0 < (star w).im := by
    rw [Complex.star_def, Complex.conj_im]
    exact not_lt.mpr (neg_nonpos.mpr hw.le)
  simp only [Multiset.filter_add, Multiset.filter_singleton, ite_eq_left hw, ite_eq_right hw',
    Multiset.card_add, Multiset.card_singleton, show (∅ : Multiset ℂ).card = 0 from rfl, zero_add] at h₁
  unfold upstairs
  omega

theorem det_nonzero {S M : Matrix (Fin n) (Fin n) (Polynomial ℂ)} {g : Polynomial ℂ}
    (hm : ∀ t : ℝ, (ev t M).PosDef)
    (hg : ∀ t : ℝ, 0 < g.eval (t:ℂ) ∧ (ev t S)ᴴ * ev t S = g.eval (t:ℂ) • ev t M)
    (t : ℝ) : S.det.eval (t:ℂ) ≠ 0 := by
  rw [← ev_det]
  have hu := (hm t).isUnit
  have hn := ((ev t M).isUnit_iff_isUnit_det.mp hu).ne_zero
  have h := congrArg Matrix.det (hg t).2
  rw [det_mul, det_smul] at h
  intro he
  rw [he, mul_zero] at h
  exact mul_ne_zero (pow_ne_zero _ (hg t).1.ne') hn h.symm

/-- Among polynomial Gram factors choose one with the fewest upper
half-plane zeros. A rank-one reflection would move any remaining zero. -/
theorem stable_factor (hn : 0 < n)
    {S M : Matrix (Fin n) (Fin n) (Polynomial ℂ)} {g : Polynomial ℂ}
    (hm : ∀ t : ℝ, (ev t M).PosDef)
    (hg : ∀ t : ℝ, 0 < g.eval (t:ℂ) ∧ (ev t S)ᴴ * ev t S = g.eval (t:ℂ) • ev t M) :
    ∃ T : Matrix (Fin n) (Fin n) (Polynomial ℂ),
      (∀ t : ℝ, 0 < g.eval (t:ℂ) ∧ (ev t T)ᴴ * ev t T = g.eval (t:ℂ) • ev t M) ∧
      ∀ z : ℂ, 0 ≤ z.im → T.det.eval z ≠ 0 := by
  classical
  let P := fun k : ℕ => ∃ T : Matrix (Fin n) (Fin n) (Polynomial ℂ),
    (∀ t : ℝ, 0 < g.eval (t:ℂ) ∧ (ev t T)ᴴ * ev t T = g.eval (t:ℂ) • ev t M) ∧
      upstairs T.det = k
  have he : ∃ k, P k := ⟨_,S,hg,rfl⟩
  obtain ⟨T,ht,hu⟩ := Nat.find_spec he
  refine ⟨T,ht,?_⟩
  intro z hz hzero
  have h₀ := det_nonzero hm ht
  rcases hz.eq_or_lt with hz|hz
  · have hh : (z.re:ℂ) = z := by
      exact Complex.ext rfl (by simpa using hz)
    exact h₀ z.re (by rwa [hh])
  obtain ⟨U,hu',c,hc,hd⟩ := peel hn hzero
  have htn : T.det ≠ 0 := fun h => h₀ 0 (by rw [h, eval_zero])
  have hlt : upstairs U.det < Nat.find he :=
    (upstairs_decrease hz htn hc hd).trans_eq hu
  exact Nat.find_min he hlt ⟨U,fun t => ⟨(ht t).1,(hu' t).trans (ht t).2⟩,rfl⟩

end Lee.HV

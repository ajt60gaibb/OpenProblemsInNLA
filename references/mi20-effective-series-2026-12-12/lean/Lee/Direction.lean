import Lee.CertSmall
import Lee.CertDual

/-!
A single quantitative extension problem for scalar trace inequalities.
This formulation does not refer to an unknown Lee constant, a grid,
a determinantal representation, or a putative optimizer.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert
open Lee.Pair Lee.Cost Lee.Block Matrix
open scoped Matrix ComplexOrder
variable {m n : ℕ} {e p t r : ℝ}

/-- The exact tests of the linear combination of traces at orders up to n. -/
def Tests (m n : ℕ) (p t r : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n → ∀ X Y : Matrix (Fin k) (Fin k) ℂ, X.PosSemidef → Y.PosSemidef →
    fidelityPower p X Y ≤ t * spectralSum (fun x => x ^ p) Y + r * traceGap m p X Y

/-- The analytic estimate proved as Cert.traceExtension in Unrestricted. A small additive slack is allowed on the
larger matrices. The right side uses the homogeneous scale tr Y^p + tr |X-Y|^p. -/
def TraceExtension (m : ℕ) (p : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∀ t r : ℝ, 1 ≤ t → t ≤ Paper.K m → 0 ≤ r → r ≤ t →
    Tests m (small m e) p t r →
    ∀ k : ℕ, ∀ X Y : Matrix (Fin k) (Fin k) ℂ, X.PosSemidef → Y.PosSemidef →
      fidelityPower p X Y ≤ t * spectralSum (fun x => x ^ p) Y + r * traceGap m p X Y +
        e / ((m:ℝ)+1) * (spectralSum (fun x => x ^ p) Y +
          posTrace p (X-Y) + negTrace p (X-Y))

theorem tests_iff (hm : 2 ≤ m) (hp : 1 < p) :
    Tests m n p t r ↔ ∀ s : Sample m p n, s.u ≤ t * s.v + r * s.g := by
  constructor
  · intro h s
    obtain ⟨P,N,u,v,hh⟩ := s
    obtain ⟨k,hk,X,Y,hx,hy,rfl,rfl,rfl,rfl⟩ := hh
    simp only [Sample.g, gap_eq hm hp]
    exact h k hk X Y hx hy
  intro h k hk X Y hx hy
  let s : Sample m p n := ⟨_,_,_,_,⟨k,hk,X,Y,hx,hy,rfl,rfl,rfl,rfl⟩⟩
  have hh := h s
  simpa only [s, Sample.g, gap_eq hm hp] using hh

/-- A common scalar multiplier for every small matrix pair, without
the extension hypothesis. -/
theorem small_tests (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (he : 0 < e) (he' : e < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ price m p e ∧ Tests m (small m e) p (price m p e) r := by
  have h : ∀ s : Sample m p (small m e + small m e),
      s.u ≤ price m p e * (s.v + max s.g 0) := by
    rw [small_double]
    exact sample_bound hm hp hp' he he'
  obtain ⟨r,h0,ht,h₁⟩ := dual hm hp (price_pos hm hp hp' he).le h
  exact ⟨r,h0,ht,(tests_iff hm hp).mpr h₁⟩

theorem price_bounds (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (he : 0 < e) (he' : e < 1) :
    1 ≤ price m p e ∧ price m p e ≤ Paper.K m := by
  have hm' : 1 ≤ m := by omega
  have h1 := one_le_fixed hm' (cost_pos hm e) hp.le hp'.le
  have h2 := (Real.rpow_le_rpow (zero_le_one.trans h1)
    (Direct.fixed_le_sharp hm' hp hp' _) (zero_lt_one.trans hp).le).trans (sharp_power_sqrt hm' hp hp')
  have hmm : (1:ℝ) ≤ m := by exact_mod_cast hm'
  have hs : Real.sqrt m ≤ (m:ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith⟩
  unfold price Paper.K
  exact ⟨(Real.one_le_rpow h1 (zero_lt_one.trans hp).le).trans (le_add_of_nonneg_right he.le),
    by linarith⟩

theorem feasible_size (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (s : Sample m p n) (hf : Feasible m p s.P s.N) :
    s.v + mass p s.P + mass p s.N ≤ ((m:ℝ)+1) * s.v := by
  have hn := s.data.mass_le_den hp
  have hb : (1:ℝ) ≤ (m:ℝ)-1 := by
    have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hb0 := zero_lt_one.trans_le hb
  have hv := (s.data.props (zero_lt_one.trans hp)).2.2.2.2.2
  rw [Feasible, mass_expand p (show 0 < m-1 by omega), Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_one, ← neg_sub (p:ℝ) 1, Real.rpow_neg hb0.le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hb0 _)] at hf
  have hh : ((m:ℝ)-1) ^ (p-1) ≤ (m:ℝ)-1 := by
    exact (Real.rpow_le_rpow_of_exponent_le hb (show p-1 ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have hc := (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hb0.le (p-1))).trans
    (mul_le_mul_of_nonneg_right hh hv)
  linarith

theorem all_bound (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (ext : TraceExtension m p)
    (he : 0 < e) (he' : e < 1) (s : Sample m p n) (hf : Feasible m p s.P s.N) :
    s.u ≤ (price m p e + e) * s.v := by
  obtain ⟨r,h0,ht,htest⟩ := small_tests hm hp hp' he he'
  obtain ⟨h1,hk⟩ := price_bounds hm hp hp' he he'
  have h := ext e he he' _ r h1 hk h0 ht htest
  have hg : r * s.g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr hf)
  have hc := mul_le_mul_of_nonneg_left (feasible_size hm hp hp' s hf)
    (show 0 ≤ e / ((m:ℝ)+1) by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hc
  have hb : s.u ≤ price m p e * s.v + r * s.g +
      e / ((m:ℝ)+1) * (s.v + mass p s.P + mass p s.N) := by
    obtain ⟨P,N,u,v,hh⟩ := s
    obtain ⟨k,_,X,Y,hx,hy,rfl,rfl,rfl,rfl⟩ := hh
    simp only [Sample.g, gap_eq hm hp, mass_pos_eq (zero_lt_one.trans hp),
      mass_neg_eq (zero_lt_one.trans hp)]
    exact h _ X Y hx hy
  linarith

theorem cost_bound (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (ext : TraceExtension m p)
    (he : 0 < e) (he' : e < 1) :
    sharp m p ^ p - fixed m (cost m e) p ^ p ≤ 2*e := by
  suffices hh : sharp m p ^ p ≤ price m p e + e by unfold price at hh; linarith
  apply least_bound hm hp hp'
  intro k hk
  obtain ⟨A,hd,hu⟩ := normalized_fixed (show 1 ≤ m by omega) hk hp.le hp'.le
  obtain ⟨P,N,h,hf⟩ := from_tuple hm hp A
  rw [hu,hd,Real.one_rpow] at h
  simpa using all_bound hm hp hp' ext he he' (n:=m*k) ⟨P,N,_,_,h⟩ hf

/-- The logarithmic estimate follows from the trace extension property.
The latter is an explicit hypothesis, not an axiom. -/
theorem order_rate (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (ext : TraceExtension m p) :
    Direct.OrderRate m p :=
  of_cost hm hp hp' (fun _ he he' => cost_bound hm hp hp' ext he he')

end Lee.Cert

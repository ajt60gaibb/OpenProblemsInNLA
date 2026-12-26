import Lee.Main

/-!
Sharp finite-order constants and rational near-maximizers. A single order
bound works over all exponents of the closed interval. No value for this
order bound is assumed in the proofs.
-/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20 Set Filter Topology

variable {m n k : ℕ} {p : ℝ}

/-- The values for the first k orders, with arbitrary complex entries. -/
def valuesThrough (m k : ℕ) (p : ℝ) : Set ℝ :=
  {x | ∃ (n : ℕ) (_ : n ≤ k) (A : Tuple m n), x = ratio p A}

/-- Sharp constant for orders at most k. -/
def sharpThrough (m k : ℕ) (p : ℝ) := sSup (valuesThrough m k p)

theorem valuesThrough_nonempty (m k : ℕ) (p : ℝ) : (valuesThrough m k p).Nonempty :=
  ⟨_,0,Nat.zero_le k,(0 : Tuple m 0),rfl⟩

theorem sharpThrough_le_sharp (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) (k : ℕ) :
    sharpThrough m k p ≤ sharp m p := by
  refine csSup_le (valuesThrough_nonempty _ _ _) ?_
  rintro _ ⟨_,_,A,rfl⟩
  exact ratio_le_sharp_Icc hm hp hp' A

theorem ratio_le_sharpThrough (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hn : n ≤ k) (A : Tuple m n) : ratio p A ≤ sharpThrough m k p := by
  have hb : BddAbove (valuesThrough m k p) := by
    refine ⟨sharp m p, ?_⟩
    rintro _ ⟨_,_,B,rfl⟩
    exact ratio_le_sharp_Icc hm hp hp' B
  exact le_csSup hb ⟨_,hn,A,rfl⟩

theorem samples_mono (m : ℕ) : Monotone (samples m) := by
  intro i k hik x hx
  obtain ⟨hn,ha⟩ := Finset.mem_sigma.mp hx
  have hni : x.1 ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  exact sample_mem (hni.trans hik) (grid_mono _ _ hik ha)

/-- Every moment is bounded by the score of an actual tuple at its own level. -/
theorem approx_witness (m k : ℕ) (p : ℝ) :
    ∃ x ∈ samples m k, approx m p k ≤ score p x := by
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image (samples m k) (score p) (samples_nonempty m k)
  refine ⟨x,hx,?_⟩
  have hx0 := score_nonneg m p x
  apply le_of_pow_le_pow_left₀ (show (2^k : ℕ) ≠ 0 by positivity) hx0
  unfold approx
  rw [moment_pow _ _ (score_nonneg m p)]
  calc
    massMoment (samples m) (score p) k ≤ (∑ i ∈ Finset.range (k+1), ∑ _x ∈ samples m i,
        atomWeight (samples m) i) * score p x ^ (2^k : ℕ) := by
      simp only [massMoment, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun y hy => ?_
      have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hle := hmax y (samples_mono m hik hy)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (score_nonneg m p y) hle _)
        (atomWeight_nonneg _ _)
    _ ≤ score p x ^ (2^k : ℕ) := mul_le_of_le_one_left (pow_nonneg hx0 _)
        (atomWeight_mass_le _ _)

theorem approx_le_sharpThrough (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) (k : ℕ) :
    approx m p k ≤ sharpThrough m k p := by
  obtain ⟨x,hx,hh⟩ := approx_witness m k p
  have hn : x.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)
  exact hh.trans (ratio_le_sharpThrough hm hp hp' hn x.2)

variable (hm : 1 ≤ m)

include hm in
/-- The order bound can be chosen independently of the exponent. -/
theorem sharpThrough_uniform :
    TendstoUniformlyOn (sharpThrough m) (sharp m) atTop (Icc 1 2) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (approx_uniform hm) ε hε] with k hk
  intro p hp
  have h := hk p hp
  rw [Real.dist_eq, abs_lt] at h
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (sharpThrough_le_sharp hm hp.1 hp.2 k))]
  exact lt_of_le_of_lt (sub_le_sub_left (approx_le_sharpThrough hm hp.1 hp.2 k) _) h.2

include hm in
/-- A single finite collection provides near-maximizers at every exponent. -/
theorem exists_grid_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ p ∈ Icc (1:ℝ) 2,
      ∃ x ∈ samples m k, sharp m p - ε < score p x ∧ score p x ≤ sharp m p := by
  refine eventually_atTop.mp ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (approx_uniform hm) ε hε] with k hk
  intro p hp
  obtain ⟨x,hx,hh⟩ := approx_witness m k p
  have h := hk p hp
  rw [Real.dist_eq, abs_lt] at h
  exact ⟨x,hx,lt_of_lt_of_le (sub_lt_comm.mp h.2) hh,ratio_le_sharp_Icc hm hp.1 hp.2 x.2⟩

end Lee

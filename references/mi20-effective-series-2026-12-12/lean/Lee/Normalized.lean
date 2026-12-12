import Lee.Sharp
import Lee.Attained

/-!
For positive tuple length and order, an extremizer at each fixed order can
be normalized to denominator one. This also removes the sign condition on
all competing coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20 Set Filter Topology

variable {m n : ℕ} {p : ℝ}

theorem one_le_fixed (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    1 ≤ fixed m n p := by
  obtain ⟨A,_,hd,he⟩ := unit_example hm p
  have ha := ratio_le_fixed hm hp hp' A
  rw [ratio, he, div_self hd.ne'] at ha
  exact ha.trans (fixed_mono hm hp hp' hn)

theorem normalized_fixed (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    ∃ A : Tuple m n, den p A = 1 ∧ num p A = fixed m n p := by
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨A,hA⟩ := fixed_attained m n hp0
  have hd : 0 < den p A := by
    refine (den_nonneg p A).lt_of_ne ?_
    intro h
    have hh := one_le_fixed hm hn hp hp'
    rw [← hA, ratio, ← h, div_zero] at hh
    exact one_pos.not_ge hh
  have hi := inv_pos.mpr hd
  refine ⟨(den p A)⁻¹ • A, ?_, ?_⟩
  · rw [den]
    simp only [Pi.smul_apply, matrixAbs_smul_nonneg hi.le, ← Finset.smul_sum,
      schattenNorm_smul_nonneg hp0 hi.le]
    exact inv_mul_cancel₀ hd.ne'
  · rw [← hA, ratio, div_eq_inv_mul]
    simp only [num, Pi.smul_apply, ← Finset.smul_sum, schattenNorm_smul_nonneg hp0 hi.le]

theorem fixed_isLeast_all (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    IsLeast {C : ℝ | ∀ A : Tuple m n, num p A ≤ C * den p A} (fixed m n p) := by
  refine ⟨fixed_bound hm hp hp', ?_⟩
  intro C hC
  obtain ⟨A,hd,he⟩ := normalized_fixed hm hn hp hp'
  simpa only [hd, he, mul_one] using hC A

/-- All sufficiently large orders, uniformly in the exponent, admit
normalized witnesses within ε of the unrestricted optimum. -/
theorem normalized_witnesses (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ Icc (1:ℝ) 2,
      ∃ A : Tuple m n, den p A = 1 ∧ num p A = fixed m n p ∧
        sharp m p - ε < num p A ∧ num p A ≤ sharp m p := by
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (1:ℕ),
    Metric.tendstoUniformlyOn_iff.mp (fixed_uniform hm) ε hε] with n hn h
  intro p hp
  obtain ⟨A,hd,he⟩ := normalized_fixed hm hn hp.1 hp.2
  have hw := h p hp
  rw [Real.dist_eq, abs_lt, ← he] at hw
  refine ⟨A,hd,he,sub_lt_comm.mp hw.2,?_⟩
  simpa only [hd, mul_one] using sharp_bound_Icc hm hp.1 hp.2 A

end Lee

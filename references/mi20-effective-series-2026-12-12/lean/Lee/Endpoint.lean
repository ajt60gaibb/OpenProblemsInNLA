import Lee.Exponent

/-!
Sharpness and continuity on the closed interval. At either endpoint the upper
bound comes from interpolation of the two sharp endpoint constants. The lower
bound uses a fixed matrix tuple approaching the supremum there.
-/

set_option autoImplicit false
noncomputable section
namespace Lee
open NLA.MI20 Set Filter Topology

variable {m n : ℕ} {p : ℝ}

private theorem exists_raw_bound (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} (A : Tuple m k), num p A ≤ C * den p A := by
  rcases hp.eq_or_lt with rfl | hl
  · exact ⟨1, zero_le_one, fun A => by rw [one_mul]; exact schattenNorm_one_sum_le A⟩
  rcases hp'.eq_or_lt with rfl | hu
  · exact ⟨_, Real.sqrt_nonneg _, fun A => schattenNorm_two_sum_le hm A⟩
  exact ⟨_, sharp_nonneg hm hl hu, fun A => sharp_bound hm hl hu A⟩

theorem values_bounded_Icc (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    BddAbove (values m p) := by
  obtain ⟨c,hc,h⟩ := exists_raw_bound hm hp hp'
  refine ⟨c, ?_⟩
  rintro _ ⟨_,A,rfl⟩
  exact ratio_le_of_bound A hc (h A)

theorem ratio_le_sharp_Icc (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) (A : Tuple m n) :
    ratio p A ≤ sharp m p :=
  le_csSup (values_bounded_Icc hm hp hp') (mem_values _ _)

theorem sharp_nonneg_Icc (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) : 0 ≤ sharp m p :=
  (ratio_nonneg _ _).trans (ratio_le_sharp_Icc hm hp hp' (0 : Tuple m 1))

theorem sharp_bound_Icc (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) (A : Tuple m n) :
    num p A ≤ sharp m p * den p A := by
  rcases (den_nonneg p A).eq_or_lt with h|h
  · obtain ⟨_,_,hb⟩ := exists_raw_bound hm hp hp'
    simpa only [← h, mul_zero] using hb A
  exact (div_le_iff₀ h).mp (ratio_le_sharp_Icc hm hp hp' A)

theorem sharp_isLeast_Icc (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    IsLeast (admissible m p) (sharp m p) :=
  ⟨⟨sharp_nonneg_Icc hm hp hp', fun A => sharp_bound_Icc hm hp hp' A⟩,
    fun _ h => sharp_le h.1 h.2⟩

/-- Interpolation with either outer exponent allowed at a boundary. -/
theorem sharp_hadamard_Icc (hm : 1 ≤ m) {p₀ p p₁ t : ℝ} (h₀ : 1 ≤ p₀)
    (h₀p : p₀ < p) (hp₁ : p < p₁) (h₁ : p₁ ≤ 2) (ht : 0 < t) (ht' : t < 1)
    (hint : 1 / p = (1-t) / p₀ + t / p₁) :
    sharp m p ≤ sharp m p₀ ^ (1-t) * sharp m p₁ ^ t := by
  have h₀' := h₀p.le.trans (hp₁.le.trans h₁)
  have h₁' := h₀.trans (h₀p.le.trans hp₁.le)
  have hl := sharp_nonneg_Icc hm h₀ h₀'
  have hu := sharp_nonneg_Icc hm h₁' h₁
  apply sharp_le (by positivity)
  intro k A
  exact schattenNorm_hadamard_three_lines h₀ h₀p hp₁ ht ht' hint hl hu
    (fun B => sharp_bound_Icc hm h₀ h₀' B) (fun B => sharp_bound_Icc hm h₁' h₁ B) A

/-- Interpolating the two endpoints gives an explicit continuous majorant. -/
theorem sharp_le_endpoint_chord (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    sharp m p ≤ (2 / p - 1) * sharp m 1 + (2 - 2 / p) * sharp m 2 := by
  rcases hp.eq_or_lt with rfl | hl
  · norm_num
  rcases hp'.eq_or_lt with rfl | hu
  · norm_num
  have hpos : 0 < p := zero_lt_one.trans hl
  have h₀ : 0 < 2 - 2 / p := sub_pos.mpr ((div_lt_iff₀ hpos).mpr (by linarith))
  have h₁ : 2 - 2 / p < 1 := by
    have := (lt_div_iff₀ hpos).mpr (show 1*p < 2 by linarith)
    linarith
  have haux : 1 / p = (1 - (2 - 2 / p)) / 1 + (2 - 2 / p) / 2 := by ring
  have hh := sharp_hadamard_Icc hm (le_refl _) hl hu (le_refl _) h₀ h₁ haux
  have he := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr h₁.le) h₀.le
    (sharp_nonneg_Icc hm (le_refl 1) (by norm_num))
    (sharp_nonneg_Icc hm (by norm_num) (le_refl 2)) (by ring)
  simpa only [show 1 - (2 - 2 / p) = 2 / p - 1 by ring] using hh.trans he

/-- Continuity of the optimum up to both endpoints. -/
theorem continuousOn_sharp_Icc (hm : 1 ≤ m) :
    ContinuousOn (sharp m) (Icc 1 2) := by
  intro p hp
  by_cases h : p ∈ Ioo (1 : ℝ) 2
  · exact ((continuousOn_sharp hm p h).continuousAt (isOpen_Ioo.mem_nhds h)).continuousWithinAt
  have he : p = 1 ∨ p = 2 := by
    have := hp.1
    have := hp.2
    simp only [Set.mem_Ioo, not_and_or, not_lt] at h
    rcases h with hlo | hhi
    · exact Or.inl (le_antisymm hlo hp.1)
    exact Or.inr (le_antisymm hp.2 hhi)
  have hmem : ∀ᶠ q in 𝓝[Icc (1:ℝ) 2] p, q ∈ Icc (1:ℝ) 2 := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨_,⟨k,A,rfl⟩,hA⟩ := exists_lt_of_lt_csSup (values_nonempty m p) hl
    have hlim := (continuousOn_ratio_Icc A p hp).tendsto
    filter_upwards [hmem, hlim.eventually_const_lt hA] with q hq hqA
    exact hqA.trans_le (ratio_le_sharp_Icc hm hq.1 hq.2 A)
  intro u hu
  let f : ℝ → ℝ := fun q => (2 / q - 1) * sharp m 1 + (2 - 2 / q) * sharp m 2
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.1).ne'
  have hf : ContinuousAt f p := by
    dsimp [f]
    fun_prop (disch := assumption)
  have hfu : f p < u := by rcases he with rfl | rfl <;> norm_num [f] <;> exact hu
  filter_upwards [hmem, hf.continuousWithinAt.tendsto.eventually_lt_const hfu] with q hq hqf
  exact (sharp_le_endpoint_chord hm hq.1 hq.2).trans_lt hqf

end Lee

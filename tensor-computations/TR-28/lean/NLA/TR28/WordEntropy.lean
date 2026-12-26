import NLA.TR28.Target

/-! Word probabilities and the entropy cover of the entire Dicke power support. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- The relative multiplicities in the original tensor. -/
def proportion {n : ℕ} (d : Fin n → ℕ) (a : Fin n) : ℝ :=
  (d a : ℝ) / (modeCount d : ℝ)

theorem proportion_pos {n : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (hd : ∀ a, 0 < d a) (a : Fin n) : 0 < proportion d a :=
  div_pos (Nat.cast_pos.mpr (hd a)) (Nat.cast_pos.mpr hk)

theorem sum_proportion {n : ℕ} (d : Fin n → ℕ) (hk : 0 < modeCount d) :
    ∑ a, proportion d a = 1 := by
  simp only [proportion, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_self (Nat.cast_ne_zero.mpr hk.ne')

/-- The same entropy as the statement, with natural logarithms. -/
def entropy {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  -∑ a, proportion d a * Real.log (proportion d a)

theorem binaryEntropy_eq {n : ℕ} (d : Fin n → ℕ) :
    binaryEntropy d = entropy d / Real.log 2 := by
  simp only [binaryEntropy, entropy, Real.logb, proportion, mul_div_assoc, Finset.sum_div, neg_div]

theorem exp_entropy_eq {n : ℕ} (d : Fin n → ℕ) :
    Real.exp (entropy d) = (2 : ℝ) ^ binaryEntropy d := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binaryEntropy_eq]
  congr 1
  have htwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

/-- Information content of one local word under the iid proportions. -/
def wordScore {n N : ℕ} (d : Fin n → ℕ) (w : Word n N) : ℝ :=
  -∑ j, Real.log (proportion d (w j))

/-- Local words of score at most the mean score per mode of a support edge. -/
def cheapWords {n : ℕ} (d : Fin n → ℕ) (N : ℕ) : Finset (Word n N) := by
  classical
  exact Finset.univ.filter (fun w => wordScore d w ≤ (N : ℝ) * entropy d)

theorem mem_cheapWords {n N : ℕ} {d : Fin n → ℕ} {w : Word n N} :
    w ∈ cheapWords d N ↔ wordScore d w ≤ (N : ℝ) * entropy d := by
  simp [cheapWords]

private def wordWeight {n N : ℕ} (d : Fin n → ℕ) (w : Word n N) : ℝ :=
  ∏ j, proportion d (w j)

private theorem weight_eq_exp {n N : ℕ} {d : Fin n → ℕ}
    (hk : 0 < modeCount d) (hd : ∀ a, 0 < d a) (w : Word n N) :
    wordWeight d w = Real.exp (-wordScore d w) := by
  rw [wordScore, neg_neg, Real.exp_sum]
  exact Finset.prod_congr rfl (fun _ _ => (Real.exp_log (proportion_pos hk hd _)).symm)

private theorem sum_wordWeight {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d) :
    ∑ w : Word n N, wordWeight d w = 1 := by
  unfold wordWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) a => proportion d a)]
  simp [sum_proportion d hk]

/-- The number of cheap words is bounded by the exponential entropy. -/
theorem cheapWords_card_le {n N : ℕ} {d : Fin n → ℕ}
    (hk : 0 < modeCount d) (hd : ∀ a, 0 < d a) :
    ((cheapWords d N).card : ℝ) ≤ Real.exp ((N : ℝ) * entropy d) := by
  have hsum : ((cheapWords d N).card : ℝ) * Real.exp (-((N : ℝ) * entropy d)) ≤ 1 := calc
    _ = ∑ _w ∈ cheapWords d N, Real.exp (-((N : ℝ) * entropy d)) := by simp
    _ ≤ ∑ w ∈ cheapWords d N, wordWeight d w := by
      apply Finset.sum_le_sum
      intro w hw
      rw [weight_eq_exp hk hd]
      exact Real.exp_le_exp.mpr (neg_le_neg (mem_cheapWords.mp hw))
    _ ≤ ∑ w : Word n N, wordWeight d w := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro w _ _
      rw [weight_eq_exp hk hd]
      exact (Real.exp_pos _).le
    _ = 1 := sum_wordWeight hk
  have hn := (le_div_iff₀ (Real.exp_pos _)).mpr hsum
  simpa [one_div, ← Real.exp_neg] using hn

private theorem sum_by_multiplicity {n : ℕ} {d : Fin n → ℕ}
    (x : TensorIndex (modeCount d) (Fin n)) (hx : dicke d x ≠ 0) (f : Fin n → ℝ) :
    ∑ i, f (x i) = ∑ a, (d a : ℝ) * f a := by
  classical
  have hcount : ∀ a, (Finset.univ.filter fun i => x i = a).card = d a := by
    by_contra h
    exact hx (if_neg h)
  rw [← Finset.sum_fiberwise' Finset.univ x f]
  exact Finset.sum_congr rfl (fun a _ => by simp [hcount])

private theorem score_sum {n N : ℕ} {d : Fin n → ℕ}
    (hk : 0 < modeCount d) (x : TensorIndex (modeCount d) (Word n N))
    (hx : dickePower d N x ≠ 0) :
    (∑ i, wordScore d (x i)) = (modeCount d : ℝ) * ((N : ℝ) * entropy d) := by
  have hcol (j : Fin N) : dicke d (fun i => x i j) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hx) j (Finset.mem_univ j)
  simp only [wordScore, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have hchange (j : Fin N) :
      (∑ i, Real.log (proportion d (x i j))) = ∑ a, (d a : ℝ) * Real.log (proportion d a) :=
    sum_by_multiplicity (fun i => x i j) (hcol j) (fun a => Real.log (proportion d a))
  simp_rw [hchange]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, entropy,
    proportion, mul_neg, neg_inj]
  have he (a : Fin n) :
      (modeCount d : ℝ) * ((d a : ℝ) / (modeCount d : ℝ) *
        Real.log ((d a : ℝ) / (modeCount d : ℝ))) =
      (d a : ℝ) * Real.log ((d a : ℝ) / (modeCount d : ℝ)) := by
    have hcast : (modeCount d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
  have heSum :
      (modeCount d : ℝ) * (∑ a, ((d a : ℝ) / (modeCount d : ℝ)) *
        Real.log ((d a : ℝ) / (modeCount d : ℝ))) =
      ∑ a, (d a : ℝ) * Real.log ((d a : ℝ) / (modeCount d : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => he a)
  rw [← heSum, mul_left_comm]

/-- Every nonzero Dicke coefficient has a cheap word in at least one mode. -/
theorem exists_cheap_mode {n N : ℕ} {d : Fin n → ℕ}
    (hk : 0 < modeCount d) (x : TensorIndex (modeCount d) (Word n N))
    (hx : dickePower d N x ≠ 0) : ∃ i, x i ∈ cheapWords d N := by
  classical
  by_contra hn
  push Not at hn
  have hs : ((modeCount d : ℝ) * ((N : ℝ) * entropy d)) < ∑ i, wordScore d (x i) := by
    have hconst : (∑ _i : Fin (modeCount d), (N : ℝ) * entropy d) =
        (modeCount d : ℝ) * ((N : ℝ) * entropy d) := by simp
    rw [← hconst]
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    · intro i _
      exact lt_of_not_ge (mt mem_cheapWords.mpr (hn i))
  exact hs.ne (score_sum hk x hx).symm

end NLA.TR28

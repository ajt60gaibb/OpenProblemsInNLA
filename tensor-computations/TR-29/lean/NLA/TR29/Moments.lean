import NLA.TR29.Coefficients

/-! From an arbitrary tensor decomposition to the affine moments used in the rank lower bound. -/

noncomputable section

namespace NLA.TR29

private def localChange (γ : ℂ) : Bool → Bool → ℂ
  | false, false => 1
  | false, true => γ
  | true, false => 0
  | true, true => 1

private def changeKernel {k : ℕ} {d : Fin k → ℕ} (γ : Fin k → ℂ)
    (v w : TensorIndex d) : ℂ :=
  ∏ i, ∏ j, localChange (γ i) (v i j) (w i j)

private theorem localChange_sum (γ a b : ℂ) (v : Bool) :
    (∑ w : Bool, localChange γ v w * (if w = true then b else a)) =
      if v = true then b else a + γ * b := by
  cases v <;> simp [localChange, add_comm]

private theorem change_power {k : ℕ} {d : Fin k → ℕ} (γ a b : Fin k → ℂ) (v : TensorIndex d) :
    (∑ w : TensorIndex d, changeKernel γ v w * powerTensor a b w) =
      powerTensor (fun i => a i + γ i * b i) b v := by
  unfold changeKernel powerTensor
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (w : Fin (d i) → Bool) =>
    ∏ j, localChange (γ i) (v i j) (w j) * (if w j = true then b i else a i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Fintype.prod_sum (fun (j : Fin (d i)) (w : Bool) =>
    localChange (γ i) (v i j) w * (if w = true then b i else a i))]
  simp only [localChange_sum]

private def singletonLabel {d : ℕ} (i : Fin d) : Fin d → Bool := fun j => decide (j = i)

private theorem secondCount_eq_one_iff {d : ℕ} (w : Fin d → Bool) :
    secondCount w = 1 ↔ ∃ i : Fin d, w = singletonLabel i := by
  classical
  unfold secondCount
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j => ?_⟩
    have hj : w j = true ↔ j = i := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        show j ∈ Finset.univ.filter (fun t => w t = true) ↔ j ∈ ({i} : Finset (Fin d)) by rw [hi]
    cases hw : w j <;> simp_all [singletonLabel]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    simp [singletonLabel]

private theorem label_injective {d : ℕ} :
    Function.Injective (singletonLabel : Fin d → Fin d → Bool) := by
  intro i j hij
  have heval := congrFun hij i
  simpa [singletonLabel] using heval.symm

private theorem sum_single_labels {d : ℕ} (f : (Fin d → Bool) → ℂ) :
    (∑ w, (if secondCount w = 1 then 1 else 0) * f w) =
      ∑ i, f (singletonLabel i) := by
  classical
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := singletonLabel)
        (fun i _ j _ h => label_injective h)]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact (secondCount_eq_one_iff w).trans (by simp only [eq_comm])

private theorem change_w_of_counts {d e : ℕ} (γ : ℂ) (he : e ≤ d) :
    (∑ w : Fin d → Bool, (if secondCount w = 1 then 1 else 0) *
        ∏ j, localChange γ (decide (j.val < e)) (w j)) =
      if e = 0 then (d : ℂ) * γ else if e = 1 then 1 else 0 := by
  classical
  rw [sum_single_labels]
  rcases e with _ | e
  · simp only [Nat.not_lt_zero, decide_false]
    have hp (i : Fin d) : (∏ j, localChange γ false (singletonLabel i j)) = γ := by
      rw [Finset.prod_eq_single i]
      · simp [singletonLabel, localChange]
      · intro j _ hji
        simp [singletonLabel, localChange, hji]
      · simp
    simp [hp, nsmul_eq_mul]
  rcases e with _ | e
  · have hd : 0 < d := by omega
    let i₀ : Fin d := ⟨0, hd⟩
    have hz (i : Fin d) : (i.val < 1) ↔ i = i₀ := by
      simp [Fin.ext_iff, i₀]
    simp only [Nat.succ_ne_zero, if_false, Nat.zero_add]
    rw [Finset.sum_eq_single i₀]
    · apply Finset.prod_eq_one
      intro j _
      by_cases hj : j = i₀ <;> simp [hz, singletonLabel, localChange, hj]
    · intro i _ hi
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      simp [hz, singletonLabel, localChange, Ne.symm hi]
    · simp
  · simp only [Nat.succ_ne_zero, if_false, Nat.reduceEqDiff]
    apply Finset.sum_eq_zero
    intro i _
    let j₀ : Fin d := ⟨0, by omega⟩
    let j₁ : Fin d := ⟨1, by omega⟩
    by_cases hi : i = j₀
    · apply Finset.prod_eq_zero (Finset.mem_univ j₁)
      have h : j₁ ≠ i := by
        subst i
        simp [Fin.ext_iff, j₀, j₁]
      have hl : j₁.val < e + 2 := by simp [j₁]
      simp [singletonLabel, localChange, h, hl]
    · apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      simp [singletonLabel, localChange, Ne.symm hi, j₀]

private theorem change_target {k : ℕ} {d : Fin k → ℕ} (γ : Fin k → ℂ)
    (e : Fin k → ℕ) (he : ∀ i, e i ≤ d i) :
    (∑ w : TensorIndex d, changeKernel γ (fun i j => decide (j.val < e i)) w * wTensor d w) =
      ∏ i, if e i = 0 then (d i : ℂ) * γ i else if e i = 1 then 1 else 0 := by
  unfold changeKernel wTensor
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (w : Fin (d i) → Bool) =>
    (∏ j, localChange (γ i) (decide (j.val < e i)) (w j)) *
      (if secondCount w = 1 then 1 else 0))]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [mul_comm] using change_w_of_counts (γ i) (he i)

/-- Full affine moments with every exponent independently ranging from zero to its block degree. -/
def MomentRule {k r : ℕ} (d : Fin k → ℕ) (γ : Fin k → ℂ) (w : Fin r → ℂ)
    (z : Fin r → Fin k → ℂ) : Prop :=
  ∀ (e : Fin k → ℕ), (∀ i, e i ≤ d i) →
    (∑ l, w l * ∏ i, z l i ^ e i) =
      ∏ i, if e i = 0 then (d i : ℂ) * γ i else if e i = 1 then 1 else 0

/-- Affine moments supplied by a fixed-size tensor decomposition. -/
def HasAffineMoments {k : ℕ} (d : Fin k → ℕ) (r : ℕ) : Prop :=
  ∃ (γ : Fin k → ℂ) (w : Fin r → ℂ) (z : Fin r → Fin k → ℂ), MomentRule d γ w z

/-- Every original decomposition yields the full complex affine moments, allowing zero weights. -/
theorem HasDecomposition.toAffineMoments {k r : ℕ} {d : Fin k → ℕ}
    (h : HasDecomposition d r) : HasAffineMoments d r := by
  classical
  obtain ⟨a, b, hab⟩ := h
  let bad (i : Fin k) : Finset ℂ := Finset.univ.image (fun l : Fin r => -a l i / b l i)
  choose γ hγ using fun i => Infinite.exists_notMem_finset (bad i)
  let A (l : Fin r) (i : Fin k) : ℂ := a l i + γ i * b l i
  let z (l : Fin r) (i : Fin k) : ℂ := b l i / A l i
  have hz (l : Fin r) (i : Fin k) : b l i = A l i * z l i := by
    by_cases hb : b l i = 0
    · simp [hb, z]
    have hA : A l i ≠ 0 := by
      intro hA
      apply hγ i
      refine Finset.mem_image.mpr ⟨l, Finset.mem_univ _, ?_⟩
      symm
      apply (eq_div_iff_mul_eq hb).2
      dsimp [A] at hA
      linear_combination hA
    exact (mul_div_cancel₀ (b l i) hA).symm
  refine ⟨γ, fun l => ∏ i, A l i ^ d i, z, ?_⟩
  intro e he
  let v : TensorIndex d := fun i j => decide (j.val < e i)
  have hv (i : Fin k) : secondCount (v i) = e i := by
    simp [secondCount, v, Fin.card_filter_val_lt, Nat.min_eq_right (he i)]
  calc
    (∑ l, (∏ i, A l i ^ d i) * ∏ i, z l i ^ e i) =
        ∑ l, powerTensor (A l) (b l) v := by
      apply Finset.sum_congr rfl
      intro l _
      rw [powerTensor_eq, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [hv, hz l i, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (he i)]
    _ = ∑ l, ∑ w, changeKernel γ v w * powerTensor (a l) (b l) w := by
      apply Finset.sum_congr rfl
      intro l _
      exact (change_power γ (a l) (b l) v).symm
    _ = ∑ w, changeKernel γ v w * (∑ l, powerTensor (a l) (b l) w) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ w, changeKernel γ v w * wTensor d w := by simp_rw [hab]
    _ = ∏ i, if e i = 0 then (d i : ℂ) * γ i else if e i = 1 then 1 else 0 :=
      change_target γ e he

end NLA.TR29

import NLA.TR29.Target

/-! Reduction of exact decompositions to the full box of blockwise coefficients. -/

noncomputable section

namespace NLA.TR29

/-- A block-tuple of exponent counts for the second basis vector. -/
def wCoefficient {k : ℕ} (e : Fin k → ℕ) : ℂ :=
  ∏ i, if e i = 1 then 1 else 0

/-- Blockwise monomial evaluation of a product of fixed-block powers. -/
def powerCoefficient {k : ℕ} (d : Fin k → ℕ) (a b : Fin k → ℂ)
    (e : Fin k → ℕ) : ℂ :=
  ∏ i, a i ^ (d i - e i) * b i ^ e i

/-- An optional scalar weight for each summand is useful in constructing decompositions. -/
def HasWeightedDecomposition {k : ℕ} (d : Fin k → ℕ) (r : ℕ) : Prop :=
  ∃ (w : Fin r → ℂ) (a b : Fin r → Fin k → ℂ),
    ∀ (e : Fin k → ℕ), (∀ i, e i ≤ d i) →
      wCoefficient e = ∑ l, w l * powerCoefficient d (a l) (b l) e

private theorem secondCount_le {d : ℕ} (v : Fin d → Bool) : secondCount v ≤ d := by
  unfold secondCount
  simpa using Finset.card_filter_le (s := Finset.univ) (p := fun j => v j = true)

theorem HasDecomposition.toWeighted {k r : ℕ} {d : Fin k → ℕ}
    (h : HasDecomposition d r) : HasWeightedDecomposition d r := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨fun _ => 1, a, b, fun e he => ?_⟩
  obtain ⟨v, hv⟩ := exists_counts he
  simpa only [wTensor, wCoefficient, powerCoefficient, powerTensor_eq, hv, one_mul] using h v

private theorem scalePower {k : ℕ} (d e : Fin k → ℕ) (he : ∀ i, e i ≤ d i)
    (s a b : Fin k → ℂ) :
    powerCoefficient d (fun i => s i * a i) (fun i => s i * b i) e =
      (∏ i, s i ^ d i) * powerCoefficient d a b e := by
  unfold powerCoefficient
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hs : s i ^ d i = s i ^ (d i - e i) * s i ^ e i := by
    rw [← pow_add, Nat.sub_add_cancel (he i)]
  rw [mul_pow, mul_pow, hs]
  ring

/-- Over the complex numbers, weights are absorbed in one block by taking a root. -/
theorem HasWeightedDecomposition.toUnweighted {k r : ℕ} {d : Fin k → ℕ}
    (h : HasWeightedDecomposition d r) (i₀ : Fin k) (hd : 0 < d i₀) :
    HasDecomposition d r := by
  classical
  obtain ⟨w, a, b, h⟩ := h
  choose z hz using fun l => IsAlgClosed.exists_pow_nat_eq (w l) hd
  let s (l : Fin r) (i : Fin k) : ℂ := if i = i₀ then z l else 1
  have hs (l : Fin r) : (∏ i, s l i ^ d i) = w l := by
    rw [Finset.prod_eq_single i₀]
    · simp [s, hz]
    · intro i _ hi
      simp [s, hi]
    · simp
  refine ⟨fun l i => s l i * a l i, fun l i => s l i * b l i, fun v => ?_⟩
  change wCoefficient (fun i => secondCount (v i)) = _
  rw [h _ fun i => secondCount_le (v i)]
  simp only [powerTensor_eq]
  apply Finset.sum_congr rfl
  intro l _
  rw [← hs l, ← scalePower d (fun i => secondCount (v i)) (fun i => secondCount_le (v i))]
  rfl

end NLA.TR29

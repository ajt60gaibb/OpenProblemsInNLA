import NLA.TR28.FixedFiber
import NLA.TR28.WordEntropy

/-! Conditional quotient-fiber entropy for the Dicke collision subspaces. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- Tight integer labels regarded as a rational column vector. -/
def tightVector {n : ℕ} {d : Fin n → ℕ} (x : DickeSupport d) : Fin (modeCount d) → ℚ :=
  fun i => (tightLabel d (x.val i) : ℚ)

/-- The conditions on a difference span for a pair with a shared local word. -/
def FixedModeDifference {k : ℕ} (j : Fin k) (V : Submodule ℚ (Fin k → ℚ)) : Prop :=
  ∀ v ∈ V, v j = 0 ∧ (∑ i, v i) = 0

private def dropMode {k : ℕ} {j : Fin k} {V : Submodule ℚ (Fin k → ℚ)}
    (hV : FixedModeDifference j V) : V →ₗ[ℚ] zeroSum (Other j) :=
  { toFun v := ⟨fun i => v.val i.val, by
      rw [mem_zeroSum]
      have hsum := other_sum_add j v.val
      rwa [(hV v.val v.property).1, (hV v.val v.property).2, add_zero] at hsum⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private theorem dropMode_injective {k : ℕ} {j : Fin k} {V : Submodule ℚ (Fin k → ℚ)}
    (hV : FixedModeDifference j V) : Function.Injective (dropMode hV) := by
  intro u v h
  apply Subtype.ext
  funext i
  by_cases hi : i = j
  · subst i
    exact ((hV u.val u.property).1).trans ((hV v.val v.property).1).symm
  · exact congrFun (congrArg Subtype.val h) ⟨i, hi⟩

private theorem shared_letter_of_related {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    {j : Fin (modeCount d)} {V : Submodule ℚ (Fin (modeCount d) → ℚ)}
    (hV : FixedModeDifference j V) {x y : DickeSupport d} (h : related tightVector V x y) :
    y.val j = x.val j := by
  have hz := (hV (tightVector y - tightVector x) h).1
  change (tightLabel d (y.val j) : ℚ) - (tightLabel d (x.val j) : ℚ) = 0 at hz
  exact tightLabel_injective (by omega) (Int.cast_injective (sub_eq_zero.mp hz))

private theorem dropMode_related {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    {j : Fin (modeCount d)} {V : Submodule ℚ (Fin (modeCount d) → ℚ)}
    (hV : FixedModeDifference j V) {a : Fin n} (x y : supportFiber (d := d) j a) :
    related (fiberCenter hk j a) (LinearMap.range (dropMode hV)) x y ↔
      related tightVector V x.val y.val := by
  unfold related
  constructor
  · rintro ⟨v, hv⟩
    have heq : v.val = tightVector y.val - tightVector x.val := by
      funext i
      by_cases hi : i = j
      · subst i
        change v.val j = tightVector y.val j - tightVector x.val j
        rw [(hV v.val v.property).1]
        simp [tightVector, mem_supportFiber.mp x.property, mem_supportFiber.mp y.property]
      · have h := congrFun (congrArg Subtype.val hv) ⟨i, hi⟩
        change v.val i =
          (tightVector y.val i + (tightLabel d a : ℚ) / (Fintype.card (Other j) : ℚ)) -
          (tightVector x.val i + (tightLabel d a : ℚ) / (Fintype.card (Other j) : ℚ)) at h
        simpa using h
    exact heq ▸ v.property
  · intro h
    refine ⟨⟨tightVector y.val - tightVector x.val, h⟩, ?_⟩
    apply Subtype.ext
    funext i
    change tightVector y.val i.val - tightVector x.val i.val =
      (tightVector y.val i.val + (tightLabel d a : ℚ) / (Fintype.card (Other j) : ℚ)) -
      (tightVector x.val i.val + (tightLabel d a : ℚ) / (Fintype.card (Other j) : ℚ))
    ring

private theorem center_cosetFiber_card {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    {j : Fin (modeCount d)} {V : Submodule ℚ (Fin (modeCount d) → ℚ)}
    (hV : FixedModeDifference j V) {a : Fin n} (x : supportFiber (d := d) j a) :
    (cosetFiber (fiberCenter hk j a) (LinearMap.range (dropMode hV)) x).card =
      (cosetFiber tightVector V x.val).card := by
  let E : cosetFiber (fiberCenter hk j a) (LinearMap.range (dropMode hV)) x ≃
      cosetFiber tightVector V x.val :=
    { toFun y := ⟨y.val.val, mem_cosetFiber.mpr ((dropMode_related hk hV x y.val).mp
          (mem_cosetFiber.mp y.property))⟩
      invFun y := by
        have hy := mem_cosetFiber.mp y.property
        have hyj : y.val.val j = a :=
          (shared_letter_of_related hk hV hy).trans (mem_supportFiber.mp x.property)
        let y' : supportFiber (d := d) j a := ⟨y.val, mem_supportFiber.mpr hyj⟩
        exact ⟨y', mem_cosetFiber.mpr ((dropMode_related hk hV x y').mpr hy)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr E

private theorem supportFiber_logSum_le {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    {j : Fin (modeCount d)} {V : Submodule ℚ (Fin (modeCount d) → ℚ)}
    (hV : FixedModeDifference j V) (a : Fin n) :
    (∑ x ∈ supportFiber (d := d) j a, Real.log ((cosetFiber tightVector V x).card : ℝ)) *
        ((modeCount d - 2 : ℕ) : ℝ) ≤
      (Module.finrank ℚ V : ℝ) *
        (((supportFiber (d := d) j a).card : ℝ) * Real.log ((supportFiber (d := d) j a).card : ℝ)) := by
  have h := centered_fiberLogSum_le_dim hk j a (LinearMap.range (dropMode hV))
  rw [LinearMap.finrank_range_of_inj (dropMode_injective hV)] at h
  have hsum :
      fiberLogSum (fiberCenter hk j a) (LinearMap.range (dropMode hV)) =
        ∑ x ∈ supportFiber (d := d) j a, Real.log ((cosetFiber tightVector V x).card : ℝ) := by
    unfold fiberLogSum
    simp_rw [center_cosetFiber_card hk hV]
    exact (Finset.sum_subtype (p := fun x => x ∈ supportFiber (d := d) j a)
      (supportFiber (d := d) j a) (fun _ => Iff.rfl)
      (fun x => Real.log ((cosetFiber tightVector V x).card : ℝ))).symm
  rwa [hsum] at h

private theorem sum_marginal_logs {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    (hd : ∀ a, 0 < d a) (j : Fin (modeCount d)) :
    (∑ a, ((supportFiber (d := d) j a).card : ℝ) * Real.log ((supportFiber (d := d) j a).card : ℝ)) =
      (Fintype.card (DickeSupport d) : ℝ) * (Real.log (Fintype.card (DickeSupport d) : ℝ) - entropy d) := by
  let M : ℝ := Fintype.card (DickeSupport d)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hsize (a : Fin n) : ((supportFiber (d := d) j a).card : ℝ) = M * proportion d a := by
    unfold proportion
    have hc : 0 < (modeCount d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← mul_div_assoc]
    apply (eq_div_iff hc.ne').mpr
    rw [mul_comm ((supportFiber (d := d) j a).card : ℝ)]
    dsimp [M]
    exact_mod_cast supportFiber_size (d := d) j a
  have hp (a : Fin n) : 0 < proportion d a := proportion_pos (by omega) hd a
  simp_rw [hsize, Real.log_mul hM.ne' (hp _).ne', mul_assoc]
  rw [← Finset.mul_sum]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_proportion _ (by omega)]
  simp [entropy, M]

/-- The exact Dicke quotient-fiber entropy bound at every shared mode. -/
theorem dicke_fiberLogSum_le {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    (hd : ∀ a, 0 < d a) {j : Fin (modeCount d)}
    {V : Submodule ℚ (Fin (modeCount d) → ℚ)} (hV : FixedModeDifference j V) :
    fiberLogSum tightVector V * ((modeCount d - 2 : ℕ) : ℝ) ≤
      (Module.finrank ℚ V : ℝ) * (Fintype.card (DickeSupport d) : ℝ) *
        (Real.log (Fintype.card (DickeSupport d) : ℝ) - entropy d) := by
  have h := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => supportFiber_logSum_le hk hV a)
  rw [← Finset.mul_sum, ← Finset.sum_mul, sum_marginal_logs hk hd j, ← mul_assoc] at h
  unfold fiberLogSum
  have hsum := Finset.sum_fiberwise
    (Finset.univ : Finset (DickeSupport d)) (fun x => x.val j)
    (fun x => Real.log ((cosetFiber tightVector V x).card : ℝ))
  exact hsum ▸ h

/-- The entropy of one marginal is at most the uniform full-support entropy. -/
theorem entropy_le_log_support {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    (hd : ∀ a, 0 < d a) :
    entropy d ≤ Real.log (Fintype.card (DickeSupport d) : ℝ) := by
  let j : Fin (modeCount d) := ⟨0, by omega⟩
  have h := sum_marginal_logs hk hd j
  have hnonneg : 0 ≤ ∑ a, ((supportFiber (d := d) j a).card : ℝ) *
      Real.log ((supportFiber (d := d) j a).card : ℝ) := by
    apply Finset.sum_nonneg
    intro a _
    have hapos := supportFiber_card_pos j a (hd a)
    have ha : (1 : ℝ) ≤ (supportFiber j a).card := by exact_mod_cast hapos
    exact mul_nonneg (by positivity) (Real.log_nonneg ha)
  have hM : 0 < (Fintype.card (DickeSupport d) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h ▸ hnonneg) hM)

end NLA.TR28

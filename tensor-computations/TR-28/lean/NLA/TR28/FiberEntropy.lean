import TR28.Density

/-! Supermodularity of finite uniform quotient entropy, via a direct fiber count. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

variable {E : Type} {Ω : Type*} [AddCommGroup E] [Module ℚ E]

/-- Two labels are equivalent when their difference lies in the subspace. -/
def related (label : Ω → E) (U : Submodule ℚ E) (a b : Ω) : Prop :=
  label b - label a ∈ U

theorem related_refl (label : Ω → E) (U : Submodule ℚ E) (a : Ω) : related label U a a := by
  simp [related]

theorem related_symm {label : Ω → E} {U : Submodule ℚ E} {a b : Ω}
    (h : related label U a b) : related label U b a := by
  unfold related at *
  rw [← neg_sub]
  exact U.neg_mem h

theorem related_trans {label : Ω → E} {U : Submodule ℚ E} {a b c : Ω}
    (h₁ : related label U a b) (h₂ : related label U b c) : related label U a c := by
  unfold related at *
  rw [← sub_add_sub_cancel (label c) (label b) (label a)]
  exact U.add_mem h₂ h₁

local instance (label : Ω → E) (U : Submodule ℚ E) (a b : Ω) : Decidable (related label U a b) :=
  Classical.propDecidable _

variable [Fintype Ω]

/-- The finite fiber of an equivalence class of labels. -/
def cosetFiber (label : Ω → E) (U : Submodule ℚ E) (a : Ω) : Finset Ω := by
  classical
  exact Finset.univ.filter (related label U a)

theorem mem_cosetFiber {label : Ω → E} {U : Submodule ℚ E} {a b : Ω} :
    b ∈ cosetFiber label U a ↔ related label U a b := by
  classical
  simp [cosetFiber]

theorem cosetFiber_pos (label : Ω → E) (U : Submodule ℚ E) (a : Ω) :
    0 < (cosetFiber label U a).card :=
  Finset.card_pos.mpr ⟨a, mem_cosetFiber.mpr (related_refl label U a)⟩

theorem cosetFiber_congr {label : Ω → E} {U : Submodule ℚ E} {a b : Ω}
    (h : related label U a b) : cosetFiber label U a = cosetFiber label U b := by
  classical
  ext x
  simp only [mem_cosetFiber]
  exact ⟨related_trans (related_symm h), related_trans h⟩

/-- This is the uniform conditional entropy multiplied by the alphabet cardinality. -/
def fiberLogSum (label : Ω → E) (U : Submodule ℚ E) : ℝ :=
  ∑ a, Real.log ((cosetFiber label U a).card : ℝ)

private def crossWeight (label : Ω → E) (U V : Submodule ℚ E) (a x y : Ω) : ℝ := by
  classical
  exact if related label U a x ∧ related label V a y then
    (((cosetFiber label (U ⊔ V) a).card : ℝ) * ((cosetFiber label (U ⊓ V) a).card : ℝ))⁻¹
  else 0

private theorem sum_crossWeight_left (label : Ω → E) (U V : Submodule ℚ E) (a : Ω) :
    (∑ x, ∑ y, crossWeight label U V a x y) =
      (((cosetFiber label U a).card : ℝ) * ((cosetFiber label V a).card : ℝ)) /
        (((cosetFiber label (U ⊔ V) a).card : ℝ) * ((cosetFiber label (U ⊓ V) a).card : ℝ)) := by
  classical
  let c : ℝ := (((cosetFiber label (U ⊔ V) a).card : ℝ) * ((cosetFiber label (U ⊓ V) a).card : ℝ))⁻¹
  have h (x : Ω) : (∑ y, crossWeight label U V a x y) =
      if related label U a x then ((cosetFiber label V a).card : ℝ) * c else 0 := by
    by_cases hx : related label U a x
    · simp only [crossWeight, hx, true_and, if_true, ← Finset.sum_filter, c]
      change (∑ _y ∈ cosetFiber label V a, c) = _
      rw [Finset.sum_const, nsmul_eq_mul]
    · simp [crossWeight, hx]
  simp_rw [h]
  rw [← Finset.sum_filter]
  change (∑ _x ∈ cosetFiber label U a, ((cosetFiber label V a).card : ℝ) * c) = _
  simp only [Finset.sum_const, nsmul_eq_mul, c, div_eq_mul_inv]
  ring

private theorem sum_crossWeight_right (label : Ω → E) (U V : Submodule ℚ E) (x y : Ω) :
    (∑ a, crossWeight label U V a x y) ≤
      if related label (U ⊔ V) x y then ((cosetFiber label (U ⊔ V) x).card : ℝ)⁻¹ else 0 := by
  classical
  let s := Finset.univ.filter (fun a => related label U a x ∧ related label V a y)
  have hrewrite :
      (∑ a, crossWeight label U V a x y) =
        ∑ a ∈ s,
          (((cosetFiber label (U ⊔ V) a).card : ℝ) * ((cosetFiber label (U ⊓ V) a).card : ℝ))⁻¹ := by
    simp [crossWeight, s, Finset.sum_filter]
  rw [hrewrite]
  by_cases hs : s.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hs
    have ha₀rel := (Finset.mem_filter.mp ha₀).2
    have hxy : related label (U ⊔ V) x y :=
      related_trans (related_symm ((le_sup_left : U ≤ U ⊔ V) ha₀rel.1)) ((le_sup_right : V ≤ U ⊔ V) ha₀rel.2)
    have hs' : s = cosetFiber label (U ⊓ V) a₀ := by
      ext a
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, mem_cosetFiber]
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨related_trans ha₀rel.1 (related_symm hx), related_trans ha₀rel.2 (related_symm hy)⟩
      · intro h
        exact ⟨related_trans (related_symm h.1) ha₀rel.1, related_trans (related_symm h.2) ha₀rel.2⟩
    have hw (a : Ω) (ha : a ∈ s) :
        (((cosetFiber label (U ⊔ V) a).card : ℝ) * ((cosetFiber label (U ⊓ V) a).card : ℝ))⁻¹ =
          (((cosetFiber label (U ⊔ V) x).card : ℝ) * (s.card : ℝ))⁻¹ := by
      have hbig : related label (U ⊔ V) a x := (le_sup_left : U ≤ U ⊔ V) (Finset.mem_filter.mp ha).2.1
      have hsmall := mem_cosetFiber.mp (hs' ▸ ha)
      rw [cosetFiber_congr hbig, ← cosetFiber_congr hsmall, ← hs']
    rw [if_pos hxy, Finset.sum_congr rfl hw]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hsc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a₀, ha₀⟩).ne'
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hsc, one_mul]
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [hempty, Finset.sum_empty]
    split_ifs <;> positivity

private theorem sum_crossWeight_le (label : Ω → E) (U V : Submodule ℚ E) :
    (∑ a,
      (((cosetFiber label U a).card : ℝ) * ((cosetFiber label V a).card : ℝ)) /
        (((cosetFiber label (U ⊔ V) a).card : ℝ) * ((cosetFiber label (U ⊓ V) a).card : ℝ)))
      ≤ (Fintype.card Ω : ℝ) := by
  classical
  simp_rw [← sum_crossWeight_left]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ x : Ω, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ y, if related label (U ⊔ V) x y then
            ((cosetFiber label (U ⊔ V) x).card : ℝ)⁻¹ else 0 :=
          Finset.sum_le_sum (fun y _ => sum_crossWeight_right label U V x y)
        _ = 1 := by
          rw [← Finset.sum_filter]
          change (∑ _y ∈ cosetFiber label (U ⊔ V) x,
            ((cosetFiber label (U ⊔ V) x).card : ℝ)⁻¹) = _
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (cosetFiber_pos label _ x).ne')
    _ = _ := by simp

/-- Entropy in the coset fibers is supermodular in the actual subspaces. -/
theorem fiberLogSum_supermodular (label : Ω → E) :
    TR28.SubmoduleSupermodular (fiberLogSum label) := by
  classical
  intro U V
  have hp (W : Submodule ℚ E) (a : Ω) : 0 < ((cosetFiber label W a).card : ℝ) :=
    Nat.cast_pos.mpr (cosetFiber_pos label W a)
  have hpoint (a : Ω) :
      Real.log ((cosetFiber label U a).card : ℝ) + Real.log ((cosetFiber label V a).card : ℝ) -
        (Real.log ((cosetFiber label (U ⊔ V) a).card : ℝ) +
          Real.log ((cosetFiber label (U ⊓ V) a).card : ℝ)) ≤
      (((cosetFiber label U a).card : ℝ) * ((cosetFiber label V a).card : ℝ)) /
        (((cosetFiber label (U ⊔ V) a).card : ℝ) * ((cosetFiber label (U ⊓ V) a).card : ℝ)) - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hp U a) (hp V a))
      (mul_pos (hp (U ⊔ V) a) (hp (U ⊓ V) a)))
    rw [Real.log_div (mul_ne_zero (hp U a).ne' (hp V a).ne')
      (mul_ne_zero (hp (U ⊔ V) a).ne' (hp (U ⊓ V) a).ne'),
      Real.log_mul (hp U a).ne' (hp V a).ne',
      Real.log_mul (hp (U ⊔ V) a).ne' (hp (U ⊓ V) a).ne'] at h
    exact h
  have hsum := Finset.sum_le_sum (fun a (_ha : a ∈ Finset.univ) => hpoint a)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hcross := sum_crossWeight_le label U V
  unfold fiberLogSum
  linarith

theorem fiberLogSum_bot (label : Ω → E) (hlabel : Function.Injective label) :
    fiberLogSum label ⊥ = 0 := by
  classical
  have hs (a : Ω) : cosetFiber label ⊥ a = {a} := by
    ext b
    simp [mem_cosetFiber, related, sub_eq_zero, hlabel.eq_iff]
  simp [fiberLogSum, hs]

theorem fiberLogSum_top (label : Ω → E) :
    fiberLogSum label ⊤ = (Fintype.card Ω : ℝ) * Real.log (Fintype.card Ω : ℝ) := by
  classical
  have hs (a : Ω) : cosetFiber label ⊤ a = Finset.univ := by
    ext b
    simp [mem_cosetFiber, related]
  simp [fiberLogSum, hs]

theorem fiberLogSum_finite (label : Ω → E) :
    (Set.range (fiberLogSum label)).Finite := by
  classical
  let f (sizes : Ω → Fin (Fintype.card Ω + 1)) : ℝ :=
    ∑ a, Real.log (sizes a : ℕ)
  apply (Set.finite_range f).subset
  rintro _ ⟨U, rfl⟩
  refine ⟨fun a => ⟨(cosetFiber label U a).card, Nat.lt_succ_of_le ?_⟩, rfl⟩
  exact Finset.card_le_univ _

/-- A permutation of the labeled alphabet transports each coset fiber exactly. -/
theorem fiberLogSum_map (label : Ω → E) (g : E ≃ₗ[ℚ] E) (e : Ω ≃ Ω)
    (hlabel : ∀ a, label (e a) = g (label a)) (U : Submodule ℚ E) :
    fiberLogSum label (U.map g.toLinearMap) = fiberLogSum label U := by
  classical
  have hf (a : Ω) :
      (cosetFiber label U a).card = (cosetFiber label (U.map g.toLinearMap) (e a)).card := by
    let f : cosetFiber label U a ≃ cosetFiber label (U.map g.toLinearMap) (e a) :=
      e.subtypeEquiv (fun x => by
        simp only [mem_cosetFiber, related, hlabel, ← map_sub, Submodule.mem_map]
        constructor
        · intro h
          exact ⟨label x - label a, h, rfl⟩
        · rintro ⟨v, hv, he⟩
          exact g.injective he ▸ hv)
    simpa only [Fintype.card_coe] using Fintype.card_congr f
  unfold fiberLogSum
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl (fun a _ => by rw [hf])

/-- Irreducible coordinate symmetry bounds entropy in an arbitrary subspace. -/
theorem fiberLogSum_le_dim {A : Set (E ≃ₗ[ℚ] E)} [FiniteDimensional ℚ E]
    (label : Ω → E) (ht : 0 < Module.finrank ℚ E)
    (hlabel : Function.Injective label)
    (hsym : ∀ g ∈ A, ∃ e : Ω ≃ Ω, ∀ a, label (e a) = g (label a))
    (hirred : TR28.IrreducibleUnder A) (U : Submodule ℚ E) :
    fiberLogSum label U * (Module.finrank ℚ E : ℝ) ≤
      (Module.finrank ℚ U : ℝ) * ((Fintype.card Ω : ℝ) * Real.log (Fintype.card Ω : ℝ)) := by
  rw [← fiberLogSum_top label]
  apply TR28.invariant_supermodular_density E ht A (fiberLogSum label)
      (fiberLogSum_finite label) (fiberLogSum_bot label hlabel) (fiberLogSum_supermodular label) ?_ hirred U
  intro g hg W
  obtain ⟨e, he⟩ := hsym g hg
  exact fiberLogSum_map label g e he W

end NLA.TR28

import Mathlib
import TR28.Density

/-! The standard rational permutation action on the zero-sum coordinates. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

variable {ι : Type} [Fintype ι]

/-- Coordinate sum as a rational linear map. -/
def sumCoordinates (ι : Type) [Fintype ι] : (ι → ℚ) →ₗ[ℚ] ℚ :=
  { toFun x := ∑ i, x i
    map_add' x y := by simp [Finset.sum_add_distrib]
    map_smul' c x := by simp [Finset.mul_sum] }

/-- The hyperplane of coordinate tuples with sum zero. -/
def zeroSum (ι : Type) [Fintype ι] : Submodule ℚ (ι → ℚ) :=
  LinearMap.ker (sumCoordinates ι)

theorem mem_zeroSum (x : ι → ℚ) : x ∈ zeroSum ι ↔ (∑ i, x i) = 0 :=
  LinearMap.mem_ker

theorem zeroSum_finrank [Nonempty ι] :
    Module.finrank ℚ (zeroSum ι) = Fintype.card ι - 1 := by
  classical
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hs : Function.Surjective (sumCoordinates ι) := by
    intro x
    exact ⟨Pi.single i x, by simp [sumCoordinates, Pi.single_apply]⟩
  have hd := LinearMap.finrank_range_add_finrank_ker (sumCoordinates ι)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at hd
  change 1 + Module.finrank ℚ (zeroSum ι) = Fintype.card ι at hd
  omega

/-- Moving the coordinates restricts to an automorphism of the zero-sum subspace. -/
def permuteZeroSum (σ : Equiv.Perm ι) : zeroSum ι ≃ₗ[ℚ] zeroSum ι :=
  { toFun x := ⟨fun i => x.val (σ.symm i), by
      rw [mem_zeroSum, Equiv.sum_comp σ.symm x.val]
      exact (mem_zeroSum x.val).mp x.property⟩
    invFun x := ⟨fun i => x.val (σ i), by
      rw [mem_zeroSum, Equiv.sum_comp σ x.val]
      exact (mem_zeroSum x.val).mp x.property⟩
    left_inv x := by apply Subtype.ext; funext i; exact congrArg x.val (σ.symm_apply_apply i)
    right_inv x := by apply Subtype.ext; funext i; exact congrArg x.val (σ.apply_symm_apply i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private def unitDifference [DecidableEq ι] (a b : ι) : zeroSum ι :=
  ⟨Pi.single a 1 - Pi.single b 1, by
    rw [mem_zeroSum]
    simp [Finset.sum_sub_distrib, Pi.single_apply]⟩

private theorem permute_unitDifference [DecidableEq ι] (σ : Equiv.Perm ι) (a b : ι) :
    permuteZeroSum σ (unitDifference a b) = unitDifference (σ a) (σ b) := by
  apply Subtype.ext
  funext i
  simp [permuteZeroSum, unitDifference, Pi.single_apply, σ.symm_apply_eq]

private theorem swap_difference [DecidableEq ι] (x : zeroSum ι) (a b : ι) (hab : a ≠ b) :
    x - permuteZeroSum (Equiv.swap a b) x = (x.val a - x.val b) • unitDifference a b := by
  apply Subtype.ext
  funext i
  by_cases hia : i = a
  · subst i
    simp [permuteZeroSum, unitDifference, Equiv.swap_apply_def, hab]
  by_cases hib : i = b
  · subst i
    simp [permuteZeroSum, unitDifference, Equiv.swap_apply_def, hab.symm]
  · simp [permuteZeroSum, unitDifference, Equiv.swap_apply_def, hia, hib]

private theorem sum_unitDifference [DecidableEq ι] (x : zeroSum ι) (a : ι) :
    (∑ b, x.val b • unitDifference b a) = x := by
  have hx : (∑ b, x.val b) = 0 := (mem_zeroSum x.val).mp x.property
  apply Subtype.ext
  funext i
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    unitDifference, Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hx, zero_mul, sub_zero]
  rw [show (∑ b, x.val b * (if i = b then (1 : ℚ) else 0)) = x.val i by
    simp [mul_ite, Finset.sum_ite_eq]]

/-- The rational zero-sum representation is irreducible under coordinate permutations. -/
theorem zeroSum_irreducible [Nonempty ι] :
    TR28.IrreducibleUnder (Set.range (permuteZeroSum (ι := ι))) := by
  classical
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hxW, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨a⟩ := (inferInstance : Nonempty ι)
  have hsum : (∑ i, x.val i) = 0 := (mem_zeroSum x.val).mp x.property
  have hn : ¬ ∀ i, x.val i = x.val a := by
    intro h
    have hc : (Fintype.card ι : ℚ) * x.val a = 0 := by simpa [h] using hsum
    have hcard : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply hx
    apply Subtype.ext
    funext i
    exact (h i).trans ((mul_eq_zero.mp hc).resolve_left hcard)
  obtain ⟨b, hab⟩ := not_forall.mp hn
  have hab' : a ≠ b := fun h => hab (by simp [h])
  have hm (σ : Equiv.Perm ι) (u : zeroSum ι) (hu : u ∈ W) : permuteZeroSum σ u ∈ W := by
    rw [← hW _ (Set.mem_range_self σ)]
    exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩
  have hdiff : (x.val a - x.val b) • unitDifference a b ∈ W := by
    rw [← swap_difference x a b hab']
    exact W.sub_mem hxW (hm _ x hxW)
  have hunit : unitDifference a b ∈ W := by
    have hc : x.val a - x.val b ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    simpa [smul_smul, hc] using W.smul_mem (x.val a - x.val b)⁻¹ hdiff
  have hall (j : ι) : unitDifference j a ∈ W := by
    by_cases hja : j = a
    · subst j
      have hz : unitDifference a a = 0 := by apply Subtype.ext; simp [unitDifference]
      rw [hz]
      exact W.zero_mem
    · have hh := hm (Equiv.swap b j) (unitDifference a b) hunit
      rw [permute_unitDifference, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hab' (Ne.symm hja)] at hh
      have hneg : unitDifference j a = -unitDifference a j := by
        apply Subtype.ext
        simp [unitDifference, neg_sub]
      rw [hneg]
      exact W.neg_mem hh
  apply top_unique
  intro u _
  rw [← sum_unitDifference u a]
  exact W.sum_mem (fun j _ => W.smul_mem (u.val j) (hall j))

end NLA.TR28

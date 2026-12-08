import NLA.TR28.DickeSupport
import NLA.TR28.FiberEntropy

/-! The central support of a fixed-mode fiber on the rational zero-sum space. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- The modes other than the indicated original mode. -/
abbrev Other {k : ℕ} (j : Fin k) := {i : Fin k // i ≠ j}

theorem other_card {k : ℕ} (j : Fin k) : Fintype.card (Other j) = k - 1 := by
  change Fintype.card {i : Fin k // ¬ i = j} = k - 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  let : Unique {i : Fin k // i = j} :=
    { default := ⟨j, rfl⟩, uniq := fun i => Subtype.ext i.property }
  rw [Fintype.card_unique]

theorem other_sum_add {k : ℕ} {A : Type*} [AddCommMonoid A] (j : Fin k) (f : Fin k → A) :
    (∑ i : Other j, f i.val) + f j = ∑ i, f i := by
  classical
  rw [← Finset.sum_subtype (p := fun i => i ≠ j) (Finset.univ.erase j) (fun i => by simp) f]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ j)

private theorem fiber_coordinate {n : ℕ} {d : Fin n → ℕ} (j : Fin (modeCount d)) (a : Fin n)
    (x : supportFiber (d := d) j a) : x.val.val j = a :=
  mem_supportFiber.mp x.property

/-- The conditioned label is translated by its coordinate mean into the zero-sum space. -/
def fiberCenter {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d) (j : Fin (modeCount d))
    (a : Fin n) (x : supportFiber (d := d) j a) : zeroSum (Other j) := by
  let c : ℚ := (tightLabel d a : ℚ) / (Fintype.card (Other j) : ℚ)
  refine ⟨fun i => (tightLabel d (x.val.val i.val) : ℚ) + c, ?_⟩
  rw [mem_zeroSum, Finset.sum_add_distrib]
  have hz : (∑ i, (tightLabel d (x.val.val i) : ℚ)) = 0 := by
    exact_mod_cast sum_tightLabel_zero x.val
  have h := other_sum_add j (fun i => (tightLabel d (x.val.val i) : ℚ))
  rw [fiber_coordinate j a x, hz] at h
  have hcard : (Fintype.card (Other j) : ℚ) ≠ 0 := by
    rw [other_card]
    exact Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
  field_simp
  linarith

theorem fiberCenter_injective {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    (j : Fin (modeCount d)) (a : Fin n) : Function.Injective (fiberCenter (d := d) hk j a) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i = j
  · subst i
    exact (fiber_coordinate j a x).trans (fiber_coordinate j a y).symm
  · have he := congrFun (congrArg Subtype.val h) ⟨i, hi⟩
    change (tightLabel d (x.val.val i) : ℚ) + _ = (tightLabel d (y.val.val i) : ℚ) + _ at he
    exact tightLabel_injective (by omega) (Int.cast_injective (add_right_cancel he))

private def extended {k : ℕ} {j : Fin k} (σ : Equiv.Perm (Other j)) : Equiv.Perm (Fin k) :=
  σ.extendDomain (Equiv.refl (Other j))

private theorem extended_symm_fixed {k : ℕ} {j : Fin k} (σ : Equiv.Perm (Other j)) :
    (extended σ).symm j = j := by
  rw [extended, Equiv.Perm.extendDomain_symm, Equiv.Perm.extendDomain_apply_not_subtype]
  simp

private theorem extended_symm_other {k : ℕ} {j : Fin k} (σ : Equiv.Perm (Other j)) (i : Other j) :
    (extended σ).symm i.val = (σ.symm i).val := by
  rw [extended, Equiv.Perm.extendDomain_symm, Equiv.Perm.extendDomain_apply_subtype]
  · rfl

/-- Coordinate permutations of the remaining modes permute the entire fixed-mode fiber. -/
def permuteFiber {n : ℕ} {d : Fin n → ℕ} {j : Fin (modeCount d)} (a : Fin n)
    (σ : Equiv.Perm (Other j)) : supportFiber (d := d) j a ≃ supportFiber (d := d) j a :=
  (permuteSupport (extended σ)).subtypeEquiv (fun x => by
    simp only [mem_supportFiber]
    change x.val j = a ↔ x.val ((extended σ).symm j) = a
    rw [extended_symm_fixed])

/-- The centered label is equivariant under the permutations of the other modes. -/
theorem fiberCenter_permute {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    (j : Fin (modeCount d)) (a : Fin n) (σ : Equiv.Perm (Other j)) (x : supportFiber (d := d) j a) :
    fiberCenter hk j a (permuteFiber a σ x) = permuteZeroSum σ (fiberCenter hk j a x) := by
  apply Subtype.ext
  funext i
  change (tightLabel d (x.val.val ((extended σ).symm i.val)) : ℚ) + _ =
    (tightLabel d (x.val.val (σ.symm i).val) : ℚ) + _
  rw [extended_symm_other]

/-- The sum of log fiber sizes in a centered conditional alphabet obeys the dimension bound. -/
theorem centered_fiberLogSum_le_dim {n : ℕ} {d : Fin n → ℕ} (hk : 3 ≤ modeCount d)
    (j : Fin (modeCount d)) (a : Fin n) (U : Submodule ℚ (zeroSum (Other j))) :
    fiberLogSum (fiberCenter (d := d) hk j a) U * ((modeCount d - 2 : ℕ) : ℝ) ≤
      (Module.finrank ℚ U : ℝ) *
        (((supportFiber (d := d) j a).card : ℝ) * Real.log ((supportFiber (d := d) j a).card : ℝ)) := by
  have hc : 0 < Fintype.card (Other j) := by rw [other_card]; omega
  let : Nonempty (Other j) := Fintype.card_pos_iff.mp hc
  have hrank : Module.finrank ℚ (zeroSum (Other j)) = modeCount d - 2 := by
    rw [zeroSum_finrank, other_card]
    omega
  have h := fiberLogSum_le_dim (A := Set.range (permuteZeroSum (ι := Other j)))
    (fiberCenter (d := d) hk j a) (by rw [hrank]; omega) (fiberCenter_injective hk j a)
    (by rintro g ⟨σ, rfl⟩; exact ⟨permuteFiber a σ, fiberCenter_permute hk j a σ⟩)
    zeroSum_irreducible U
  simpa only [hrank, Fintype.card_coe] using h

end NLA.TR28

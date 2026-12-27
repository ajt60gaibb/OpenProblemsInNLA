import NLA.AC12.Definitions
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

open Finset

set_option autoImplicit false

namespace NLA.AC12

/-- The inclusion-exclusion formula uses the set of omitted rows. -/
def ryserValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ s ∈ (univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ s.card * ∏ j : Fin n, ∑ i ∈ sᶜ, A i j

/-- Inclusion-exclusion cancels exactly the maps that miss at least one row. -/
theorem permanent_eq_ryserValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.permanent = ryserValue A := by
  classical
  let missing (i : Fin n) : Finset (Fin n → Fin n) :=
    univ.filter fun f => i ∉ Set.range f
  let weight (f : Fin n → Fin n) : ℤ := ∏ j, A (f j) j
  let onto : Finset (Fin n → Fin n) := univ.filter Function.Surjective
  have mem_intersection (s : Finset (Fin n)) (sets : Fin n → Finset (Fin n → Fin n))
      (f : Fin n → Fin n) : f ∈ s.inf sets ↔ ∀ i ∈ s, f ∈ sets i := by
    rw [← Finset.singleton_subset_iff, Finset.le_inf_iff]
    simp only [Finset.singleton_subset_iff]
  have all_rows : (univ : Finset (Fin n)).inf (fun i => (missing i)ᶜ) = onto := by
    ext f
    simp [mem_intersection, missing, onto, Function.Surjective]
  have omit_rows (s : Finset (Fin n)) :
      s.inf missing = Fintype.piFinset (fun _ : Fin n => sᶜ) := by
    ext f
    simp only [mem_intersection, missing, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_range, not_exists, Fintype.mem_piFinset, Finset.mem_compl]
    constructor
    · intro h j hj
      exact h (f j) hj j rfl
    · intro h i hi j hj
      exact h j (hj ▸ hi)
  let permEquiv : Equiv.Perm (Fin n) ≃ onto :=
    { toFun := fun σ => ⟨σ, by simp [onto, σ.surjective]⟩
      invFun := fun f =>
        Equiv.ofBijective f.val
          ⟨Finite.injective_iff_surjective.mpr ((mem_filter.mp f.property).2),
            (mem_filter.mp f.property).2⟩
      left_inv := fun _ => Equiv.ext fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  calc
    A.permanent = ∑ f : onto, weight f :=
      Fintype.sum_equiv permEquiv _ _ fun _ => rfl
    _ = ∑ f ∈ onto, weight f := Finset.sum_attach onto weight
    _ = ryserValue A := by
      rw [← all_rows, Finset.inclusion_exclusion_sum_inf_compl, ryserValue]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [omit_rows, zsmul_eq_mul]
      change (↑((-1 : ℤ) ^ s.card) : ℤ) *
        (∑ f ∈ Fintype.piFinset (fun _ : Fin n => sᶜ), ∏ j, A (f j) j) = _
      exact congrArg (fun total : ℤ => (-1 : ℤ) ^ s.card * total)
        (Finset.sum_prod_piFinset sᶜ (fun j i : Fin n => A i j))

end NLA.AC12

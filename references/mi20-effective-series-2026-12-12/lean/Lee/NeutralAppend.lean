import Lee.Model

/-!
Direct sums of neutral blocks remain neutral, and zero eigenvalues
may be assigned to any nonempty family of coordinate blocks.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Neutral
open scoped Matrix ComplexOrder

def HasNeutral (m : ℕ) (s : Multiset ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (Q : Matrix ι ι ℂ),
    Q.IsHermitian ∧ IsNeutral m Q ∧ spec Q = s

theorem HasNeutral.add {m : ℕ} {s t : Multiset ℝ}
    (h : HasNeutral m s) (h' : HasNeutral m t) : HasNeutral m (s+t) := by
  obtain ⟨ι, _, _, Q, hq, ⟨E,he,ho,hs,hz⟩, rfl⟩ := h
  obtain ⟨κ, _, _, R, hr, ⟨F,hf,hp,ht,hw⟩, rfl⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, inferInstance, fromBlocks Q 0 0 R,
    isHermitian_fromBlocks_iff.mpr ⟨hq, conjTranspose_zero, conjTranspose_zero, hr⟩, ?_, ?_⟩
  · refine ⟨fun i => fromBlocks (E i) 0 0 (F i),
      fun i => isHermitian_fromBlocks_iff.mpr ⟨he i, conjTranspose_zero, conjTranspose_zero, hf i⟩,
      ?_, ?_, ?_⟩
    · intro i j
      by_cases hij : i = j <;> simp [fromBlocks_multiply, ho, hp, hij]
    · have hsum : ∑ i, fromBlocks (E i) 0 0 (F i) =
          fromBlocks (∑ i, E i) 0 0 (∑ i, F i) := by
        ext i j
        cases i <;> cases j <;> simp [Matrix.sum_apply]
      rw [hsum, hs, ht, fromBlocks_one]
    · intro i
      simp [fromBlocks_multiply, hz, hw]
  · rw [spec, charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
      (mul_ne_zero (charpoly_monic Q).ne_zero (charpoly_monic R).ne_zero),
      Multiset.map_add]
    rfl

theorem zeros_neutral {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    HasNeutral m (Multiset.replicate k 0) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  refine ⟨Fin k, inferInstance, inferInstance, 0, isHermitian_zero, ?_, ?_⟩
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = i₀ <;> simp [hi, isHermitian_one, isHermitian_zero]
    · intro i j
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj, Ne.symm]
    · simp
    · intro i
      simp
  · simp [spec, charpoly_zero, Multiset.nsmul_singleton]

end Lee.Pair

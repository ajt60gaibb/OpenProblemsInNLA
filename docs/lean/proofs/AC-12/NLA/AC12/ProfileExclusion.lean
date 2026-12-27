import NLA.AC12.ProfileChecker

open Finset

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.AC12

/-- A profile may be permuted and signed before a common positive scale is
removed. A failed exact check then excludes the original signed sum. -/
theorem noSignedSum_of_checkProfile_eq_false {n : ℕ} (a : Fin n → ℤ)
    (weights : Fin n → ℕ) (perm : Equiv.Perm (Fin n)) (scale : ℕ) (scalePos : 0 < scale)
    (target : ℤ) (magnitudeEq : ∀ j, (a (perm j)).natAbs = scale * weights j)
    (failed : checkProfile (List.ofFn weights) target = false)
    (signs : Fin n → ℤ) (signsAllowed : ∀ j, signs j = -1 ∨ signs j = 1) :
    (∑ j, signs j * a j) ≠ (scale : ℤ) * target := by
  intro hits
  let adjusted (j : Fin n) : ℤ :=
    if a (perm j) < 0 then -signs (perm j) else signs (perm j)
  have allowed (j : Fin n) : adjusted j = -1 ∨ adjusted j = 1 := by
    dsimp only [adjusted]
    rcases signsAllowed (perm j) with h | h <;> split <;> simp [h]
  have term (j : Fin n) : (scale : ℤ) * (adjusted j * (weights j : ℤ)) =
      signs (perm j) * a (perm j) := by
    rw [mul_left_comm, ← Nat.cast_mul, ← magnitudeEq, Int.natCast_natAbs]
    by_cases h : a (perm j) < 0
    · simp [adjusted, h, abs_of_neg h]
    · simp [adjusted, h, abs_of_nonneg (le_of_not_gt h)]
  have total : (scale : ℤ) * (∑ j, adjusted j * (weights j : ℤ)) = (scale : ℤ) * target := by
    rw [Finset.mul_sum]
    simp only [term]
    exact (Equiv.sum_comp perm (fun j => signs j * a j)).trans hits
  have value := mul_left_cancel₀ (Int.natCast_ne_zero.mpr scalePos.ne') total
  have hitProfile : checkProfile (List.ofFn weights) target = true := by
    rw [checkProfile_eq_hasSignedSum, hasSignedSum_true_iff]
    exact ⟨adjusted, allowed, value⟩
  rw [failed] at hitProfile
  contradiction

/-- It remains to prove that the enumeration covers every normalized suffix that can hit the target.
Given that certificate, the exact terminal checks imply the original result. -/
theorem refute_of_profiles (profiles : List (List ℕ))
    (checked : profiles.all (fun w => !checkProfile w 15856) = true)
    (coverage : ∀ B : Matrix (Fin 11) (Fin 11) ℤ,
      IsSign B → PositiveBelowDiagonal B → (∀ j, B (Fin.last 10) j = 1) →
      B.permanent.natAbs = 2029568 →
      ∃ (weights : Fin 11 → ℕ) (perm : Equiv.Perm (Fin 11)),
        List.ofFn weights ∈ profiles ∧
          ∀ j, (cofactors B (perm j)).natAbs = 128 * weights j) :
    ¬ OriginalConjecture := by
  apply refute_of_normalizedExclusion
  intro B sign shape normalized hit
  obtain ⟨weights, perm, mem, magnitudeEq⟩ := coverage B sign shape normalized hit
  have failed : checkProfile (List.ofFn weights) 15856 = false := by
    simpa using List.all_eq_true.mp checked _ mem
  have perSum : B.permanent = ∑ j, B 0 j * cofactors B j :=
    permanent_expandRowZero B
  rcases Int.natAbs_eq_iff.mp hit with positive | negative
  · exact noSignedSum_of_checkProfile_eq_false (cofactors B) weights perm 128 (by decide)
      15856 magnitudeEq failed (B 0) (sign 0) (perSum.symm.trans positive)
  · have flipped (j : Fin 11) : -B 0 j = -1 ∨ -B 0 j = 1 := by
      rcases sign 0 j with h | h <;> simp [h]
    have value : (∑ j, (-B 0 j) * cofactors B j) = (128 : ℤ) * 15856 := by
      simp only [neg_mul, Finset.sum_neg_distrib, ← perSum, negative]
      decide
    exact noSignedSum_of_checkProfile_eq_false (cofactors B) weights perm 128 (by decide)
      15856 magnitudeEq failed (fun j => -B 0 j) flipped value

#assert_trust kernel noSignedSum_of_checkProfile_eq_false
#assert_trust kernel refute_of_profiles

end NLA.AC12

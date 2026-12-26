import NLA.AC12.Terminal

open Finset

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.AC12

/-- A direct signed-sum search over the cofactor vector. -/
def hasSignedSum : (n : ℕ) → (Fin n → ℤ) → ℤ → Bool
  | 0, _, t => t == 0
  | n + 1, a, t =>
      hasSignedSum n (fun j => a j.succ) (t - a 0) ||
      hasSignedSum n (fun j => a j.succ) (t + a 0)

theorem hasSignedSum_true_iff (n : ℕ) (a : Fin n → ℤ) (t : ℤ) :
    hasSignedSum n a t = true ↔
      ∃ signs : Fin n → ℤ, (∀ j, signs j = -1 ∨ signs j = 1) ∧
        (∑ j, signs j * a j) = t := by
  induction n generalizing t with
  | zero =>
      constructor
      · intro h
        have ht : t = 0 := by simpa [hasSignedSum] using h
        exact ⟨fun _ => 1, fun _ => Or.inr rfl, by simp [ht]⟩
      · rintro ⟨signs, _, h⟩
        have ht : t = 0 := by simpa using h.symm
        simp [hasSignedSum, ht]
  | succ n ih =>
      simp only [hasSignedSum, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨s, hs, hsum⟩ | ⟨s, hs, hsum⟩)
        · refine ⟨Fin.cons 1 s, ?_, ?_⟩
          · intro j
            exact Fin.cases (Or.inr rfl) hs j
          · rw [Fin.sum_univ_succ, Fin.cons_zero, one_mul]
            simp only [Fin.cons_succ]
            rw [hsum]
            omega
        · refine ⟨Fin.cons (-1) s, ?_, ?_⟩
          · intro j
            exact Fin.cases (Or.inl rfl) hs j
          · rw [Fin.sum_univ_succ, Fin.cons_zero, neg_one_mul]
            simp only [Fin.cons_succ]
            rw [hsum]
            omega
      · rintro ⟨s, hs, ht⟩
        rw [Fin.sum_univ_succ] at ht
        rcases hs 0 with h | h
        · right
          refine ⟨fun j => s j.succ, fun j => hs j.succ, ?_⟩
          rw [h, neg_one_mul] at ht
          change (∑ j : Fin n, s j.succ * a j.succ) = t + a 0
          omega
        · left
          refine ⟨fun j => s j.succ, fun j => hs j.succ, ?_⟩
          rw [h, one_mul] at ht
          change (∑ j : Fin n, s j.succ * a j.succ) = t - a 0
          omega

#assert_trust kernel hasSignedSum_true_iff

end NLA.AC12

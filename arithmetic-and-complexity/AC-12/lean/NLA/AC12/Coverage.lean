import NLA.AC12.TriangularSuffix

open Finset

set_option autoImplicit false

namespace NLA.AC12

/-- Compute the next stored profile with the new sign in the last position. -/
def appendProfile {r : ℕ} (m : ℕ) (q : Finset (Fin r) → ℤ)
    (signs : Option (Fin r) → ℤ) (s : Finset (Fin (r + 1))) : ℤ :=
  updateProfile m r q signs (s.map finSuccEquivLast.toEmbedding)

theorem suffixState_eq_appendProfile {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : r + 1 ≤ n) (shape : PositiveBelowDiagonal A) :
    suffixState A h = appendProfile (n - (r + 1)) (suffixState A (by omega : r ≤ n))
      (newRowSigns A h) := by
  funext s
  have back : (s.map finSuccEquivLast.toEmbedding).map finSuccEquivLast.symm.toEmbedding = s := by
    ext j
    simp
  simpa only [back, appendProfile] using suffixState_extend A h shape
    (s.map finSuccEquivLast.toEmbedding)

/-- A transition is required only when its resulting profile passes the
permanent upper bound. -/
def TransitionClosed (layer : (r : ℕ) → Set (Finset (Fin r) → ℤ)) (target limit : ℕ) : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → r + 1 ≤ limit →
    ∀ {q}, q ∈ layer r → ∀ signs : Option (Fin r) → ℤ,
      (∀ j, signs j = -1 ∨ signs j = 1) →
      (target : ℤ) ≤ pruningBound (11 - (r + 1)) (appendProfile (11 - (r + 1)) q signs) →
      appendProfile (11 - (r + 1)) q signs ∈ layer (r + 1)

/-- A replay covers every target-hitting suffix if its layers contain the base
profile and close under each unpruned sign extension. -/
theorem suffixState_mem_of_transitionClosure
    (layer : (r : ℕ) → Set (Finset (Fin r) → ℤ)) (target limit : ℕ) (fits : limit ≤ 11)
    (initial : (fun _ => 1) ∈ layer 1) (closed : TransitionClosed layer target limit)
    (A : Matrix (Fin 11) (Fin 11) ℤ) (sign : IsSign A) (shape : PositiveBelowDiagonal A)
    (bottom : ∀ j, A (Fin.last 10) j = 1) (hit : A.permanent.natAbs = target) :
    ∀ {r : ℕ} (_ : 1 ≤ r) (h : r ≤ limit), suffixState A (h.trans fits) ∈ layer r := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
      intro hlo hhi
      by_cases first : r = 0
      · subst r
        have base : suffixState A (hhi.trans fits) = fun _ => 1 :=
          funext (suffixState_base_of_bottom_ones A bottom)
        rwa [base]
      · have old := ih (by omega) (by omega)
        have step := suffixState_eq_appendProfile A (hhi.trans fits) shape
        have bound := suffixState_pruningBound A (hhi.trans fits) sign shape hit
        rw [step] at bound ⊢
        exact closed (by omega) hhi old _ (fun j => sign _ _) bound

#assert_trust kernel suffixState_eq_appendProfile
#assert_trust kernel suffixState_mem_of_transitionClosure

end NLA.AC12

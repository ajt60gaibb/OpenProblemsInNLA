import Solution

set_option warningAsError true

namespace AC07Replay

/-- All summands must lie earlier in the strictly increasing list. -/
def catalogChain (chain : List ℕ) : Prop :=
  chain.head? = some 1 ∧ chain.Pairwise (· < ·) ∧
    ∀ value ∈ chain, value ≠ 1 →
      ∃ left ∈ chain, ∃ right ∈ chain,
        left < value ∧ right < value ∧ value = left + right

theorem chain_equivalence (chain : List ℕ) : catalogChain chain ↔ IsAdditionChain chain := by
  constructor
  · rintro ⟨head, ordered, steps⟩
    refine ⟨head, ordered, fun value member noninitial => ?_⟩
    obtain ⟨left, hleft, right, hright, _, _, sum⟩ := steps value member noninitial
    exact ⟨left, hleft, right, hright, sum⟩
  · rintro ⟨head, ordered, steps⟩
    refine ⟨head, ordered, fun value member noninitial => ?_⟩
    obtain ⟨left, hleft, right, hright, sum⟩ := steps value member noninitial
    have positive (term : ℕ) (hterm : term ∈ chain) : 0 < term := by
      cases chain with
      | nil => simp at head
      | cons first rest =>
        have hfirst : first = 1 := by simpa using head
        rcases List.mem_cons.mp hterm with rfl | hrest
        · omega
        · have hlt := (List.pairwise_cons.mp ordered).1 term hrest
          omega
    have leftPositive := positive left hleft
    have rightPositive := positive right hright
    exact ⟨left, hleft, right, hright, by omega, by omega, sum⟩

noncomputable def catalogLength (n : ℕ) : ℕ :=
  sInf {length | ∃ chain : List ℕ, catalogChain chain ∧
    chain.getLast? = some n ∧ chain.length = length + 1}

theorem length_equivalence (n : ℕ) : catalogLength n = additionChainLength n := by
  simp only [catalogLength, additionChainLength, chain_equivalence]

theorem catalog_counterexample :
    ∃ n : ℕ, 1 ≤ n ∧ n + catalogLength n - 1 < catalogLength (2 ^ n - 1) := by
  obtain ⟨n, positive, counterexample⟩ := ScholzConjecture.exists_counterexample
  refine ⟨n, by omega, ?_⟩
  simp only [length_equivalence]
  omega

theorem catalog_inequality_is_false :
    ¬ (∀ n : ℕ, 1 ≤ n → catalogLength (2 ^ n - 1) ≤ n + catalogLength n - 1) := by
  intro proposed
  obtain ⟨n, positive, counterexample⟩ := catalog_counterexample
  exact (Nat.not_lt_of_ge (proposed n positive)) counterexample

#print axioms ScholzConjecture.not_scholz_conjecture
#print axioms ScholzConjecture.exists_counterexample
#print axioms catalog_counterexample
#print axioms catalog_inequality_is_false

end AC07Replay

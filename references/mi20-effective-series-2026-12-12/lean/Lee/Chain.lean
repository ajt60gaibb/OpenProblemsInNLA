import Lee.MultAlgebra
import Lee.MultMass

/-!
Product lists for an untapered amplification. With A and B of the same
mass w, R is the sum of all j+1 mixed powers of total degree j.
S and T are the pure powers B^(j+1) and A^(j+1). The identity
A R + S = B R + T lets us complete the two boundary spectra.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
variable {A B P N : Multiset ℝ} {w p : ℝ} {d b : ℕ}

theorem Positive.plus (h : Positive A) (h' : Positive B) : Positive (A+B) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (h' x)

theorem chain (ha : Positive A) (hb : Positive B)
    (hA : mass p A = w) (hB : mass p B = w) (ca : A.card ≤ d) (cb : B.card ≤ d) (j : ℕ) :
    ∃ R S T : Multiset ℝ, Positive R ∧ Positive S ∧ Positive T ∧
      prod A R + S = prod B R + T ∧
      mass p R = (j+1:ℝ) * w^j ∧ mass p T = w^(j+1) ∧ mass p S = w^(j+1) ∧
      R.card ≤ (j+1)*d^j ∧ S.card ≤ d^(j+1) ∧ T.card ≤ d^(j+1) := by
  induction j with
  | zero =>
    refine ⟨{1},B,A,?_,hb,ha,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [Positive]
    · rw [prod_one,prod_one,add_comm]
    · simp [mass]
    · simpa using hA
    · simpa using hB
    · simp
    · simpa using cb
    · simpa using ca
  | succ j ih =>
    obtain ⟨R,S,T,hr,hs,ht,eq,er,et,es,cr,cs,ct⟩ := ih
    refine ⟨prod A R + S, prod B S, prod A T,
      (ha.prod_pos hr).plus hs, hb.prod_pos hs, ha.prod_pos ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · conv_lhs => rw [eq]
      rw [prod_add, prod_add B, ← prod_assoc, ← prod_assoc B, prod_comm A B]
      ac_rfl
    · rw [mass_add, mass_prod p ha hr, hA, er, es]
      push_cast
      ring
    · rw [mass_prod p ha ht, hA, et, pow_succ w (j+1), mul_comm]
    · rw [mass_prod p hb hs, hB, es, pow_succ w (j+1), mul_comm]
    · rw [Multiset.card_add, prod_card]
      refine (Nat.add_le_add (Nat.mul_le_mul ca cr) cs).trans ?_
      apply le_of_eq
      ring
    · rw [prod_card, pow_succ d (j+1), mul_comm (d^(j+1))]
      exact Nat.mul_le_mul cb cs
    · rw [prod_card, pow_succ d (j+1), mul_comm (d^(j+1))]
      exact Nat.mul_le_mul ca ct

theorem expand_copies (b k : ℕ) (P : Multiset ℝ) :
    expand b (k • P) = k • expand b P := by
  induction k with
  | zero => simp [expand]
  | succ k ih => rw [succ_nsmul, expand_add, ih, succ_nsmul]

theorem unexpand (hb : 0 < b) (P : Multiset ℝ) :
    expand b (P.map fun x => (b:ℝ)*x) = b • P := by
  have hh : (b:ℝ) ≠ 0 := by positivity
  simp [expand, Multiset.map_map, mul_div_cancel_left₀ _ hh]

end Lee.Pair

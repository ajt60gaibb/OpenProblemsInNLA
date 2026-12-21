import Lee.Model

/-!
Product spectra of positive lists, including their multiplicities.
The expansion that divides each entry by b and repeats it b times
commutes with this product.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair

theorem prod_comm (P N : Multiset ℝ) : prod P N = prod N P := by
  unfold prod
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]

theorem prod_assoc (P N S : Multiset ℝ) : prod (prod P N) S = prod P (prod N S) := by
  simp only [prod, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_map, Function.comp_def, mul_assoc]

theorem prod_one (P : Multiset ℝ) : prod P {1} = P := by
  induction P using Multiset.induction_on with
  | empty => simp [prod]
  | cons a P ih =>
    unfold prod at *
    rw [Multiset.cons_bind, ih]
    simp

theorem prod_add (P N S : Multiset ℝ) : prod P (N+S) = prod P N + prod P S := by
  simp only [prod, Multiset.map_add, Multiset.bind_add]

theorem prod_card (P N : Multiset ℝ) : (prod P N).card = P.card*N.card := by
  induction P using Multiset.induction_on with
  | empty => simp [prod]
  | cons a P ih =>
    unfold prod at *
    rw [Multiset.cons_bind, Multiset.card_add, Multiset.card_map, ih,
      Multiset.card_cons, add_mul, one_mul, add_comm]

private theorem bind_copies (b : ℕ) (P : Multiset ℝ) (f : ℝ → Multiset ℝ) :
    (b • P).bind f = b • P.bind f := by
  induction b with
  | zero => simp
  | succ b ih => rw [succ_nsmul, Multiset.add_bind, ih, succ_nsmul]

theorem expand_prod (b : ℕ) (P N : Multiset ℝ) :
    expand b (prod P N) = prod (expand b P) N := by
  simp only [prod, expand, Multiset.map_bind, Multiset.map_map,
    Function.comp_def, bind_copies, Multiset.bind_map, div_mul_eq_mul_div]

theorem expand_add (b : ℕ) (P N : Multiset ℝ) :
    expand b (P+N) = expand b P + expand b N := by
  rw [expand, Multiset.map_add, smul_add]
  rfl

end Lee.Pair

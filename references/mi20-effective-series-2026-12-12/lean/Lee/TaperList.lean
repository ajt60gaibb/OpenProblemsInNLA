import Lee.TaperDefs
import Lee.MultAlgebra
import Lee.MultMass

/-!
The product list in layer i has i copies of A and L-1-i copies of B.
All interior lists match in adjacent layers. The boundary weights vanish.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Taper
open Lee.Pair
variable {A B : Multiset ℝ} {w p : ℝ} {d L i : ℕ}

def times (A : Multiset ℝ) : ℕ → Multiset ℝ
  | 0 => {1}
  | j+1 => prod A (times A j)

def layer (A B : Multiset ℝ) (L i : ℕ) :=
  prod (times A i) (times B (L-1-i))

private theorem times_pos (ha : Positive A) (j : ℕ) : Positive (times A j) := by
  induction j with
  | zero => simp [times, Positive]
  | succ j ih => exact ha.prod_pos ih

private theorem times_card (A : Multiset ℝ) (j : ℕ) : (times A j).card = A.card^j := by
  induction j with
  | zero => simp [times]
  | succ j ih => rw [times, prod_card, ih, pow_succ']

private theorem times_mass (ha : Positive A) (p : ℝ) (j : ℕ) :
    mass p (times A j) = mass p A ^ j := by
  induction j with
  | zero => simp [times, mass]
  | succ j ih => rw [times, mass_prod p ha (times_pos ha j), ih, pow_succ']

theorem layer_pos (ha : Positive A) (hb : Positive B) (L i : ℕ) :
    Positive (layer A B L i) := (times_pos ha _).prod_pos (times_pos hb _)

theorem layer_mass (ha : Positive A) (hb : Positive B) (hA : mass p A = w) (hB : mass p B = w)
    (hi : i < L) : mass p (layer A B L i) = w ^ (L-1) := by
  rw [layer, mass_prod p (times_pos ha _) (times_pos hb _), times_mass ha, times_mass hb,
    hA, hB, ← pow_add, show i+(L-1-i) = L-1 by omega]

theorem layer_card (ca : A.card ≤ d) (cb : B.card ≤ d) (hi : i < L) :
    (layer A B L i).card ≤ d ^ (L-1) := by
  rw [layer, prod_card, times_card, times_card]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left ca _) (Nat.pow_le_pow_left cb _)).trans ?_
  rw [← pow_add, show i+(L-1-i) = L-1 by omega]

private theorem layer_shift (A B : Multiset ℝ) (hi : i+1 < L) :
    prod A (layer A B L i) = prod B (layer A B L (i+1)) := by
  unfold layer
  have hh : L-1-i = L-1-(i+1)+1 := by omega
  rw [hh, times, times, ← prod_assoc, ← prod_assoc B (prod A (times A i)), prod_comm B (prod A (times A i)), prod_assoc (prod A (times A i))]

private theorem scaled_prod (a : ℝ) (A B : Multiset ℝ) :
    prod (scaleList a A) B = scaleList a (prod A B) := by
  by_cases ha : a = 0
  · simp [scaleList, ha, prod]
  simp only [scaleList, ite_eq_right ha, prod, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_map, Function.comp_def, mul_assoc]

private theorem scaled_expand (b : ℕ) (a : ℝ) (A : Multiset ℝ) :
    expand b (scaleList a A) = scaleList a (expand b A) := by
  by_cases ha : a = 0
  · simp [scaleList, ha, expand]
  simp only [scaleList, ite_eq_right ha, expand, Multiset.map_nsmul, Multiset.map_map,
    Function.comp_def, mul_div_assoc]

private theorem expand_sum (b L : ℕ) (f : ℕ → Multiset ℝ) :
    expand b (∑ i ∈ Finset.range L, f i) = ∑ i ∈ Finset.range L, expand b (f i) := by
  induction L with
  | zero => simp [expand]
  | succ j ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, expand_add, ih]

theorem chain_match (b : ℕ) (P N : Multiset ℝ) (L : ℕ) (t : ℕ → ℝ)
    (h0 : t 0 = 0) (hL : t L = 0) :
    let R := layer (expand b P) N L
    expand b (∑ i ∈ Finset.range L, prod (R i) (scaleList (t (i+1)) P)) =
      ∑ i ∈ Finset.range L, prod (R i) (scaleList (t i) N) := by
  cases L with
  | zero => simp [expand]
  | succ l =>
    dsimp only
    rw [expand_sum, Finset.sum_range_succ, Finset.sum_range_succ' (fun i =>
      prod (layer (expand b P) N (l+1) i) (scaleList (t i) N))]
    have hzero (A : Multiset ℝ) : prod A 0 = 0 := by rw [prod_comm]; simp [prod]
    simp only [hL, h0, scaleList_zero, hzero, expand_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hh := Finset.mem_range.mp hi
    rw [prod_comm, expand_prod, scaled_expand, scaled_prod, prod_comm _ (scaleList _ _),
      scaled_prod, layer_shift _ _ (by omega)]
  where
    scaleList_zero (P : Multiset ℝ) : scaleList 0 P = 0 := by simp [scaleList]
    expand_zero (b : ℕ) : expand b 0 = 0 := by simp [expand]

end Lee.Taper

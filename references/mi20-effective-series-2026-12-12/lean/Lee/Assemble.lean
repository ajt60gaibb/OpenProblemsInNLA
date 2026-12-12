import Lee.TaperList
import Lee.PairResult

/-! Assemble a sequence of positive matrix pairs into a single neutral pair.
The order bound counts all tensor factors including the two ends. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Taper
open Lee.Pair
variable {n m k L : ℕ} {p : ℝ} {P N : Multiset ℝ}

theorem model_sum (p : ℝ) (n : ℕ) (X Y : ℕ → Multiset ℝ) (f g : ℕ → ℝ)
    (L : ℕ) (h : ∀ i < L, Model p n (X i) (Y i) (f i) (g i)) :
    Model p (L*n) (∑ i ∈ Finset.range L, X i) (∑ i ∈ Finset.range L, Y i)
      (∑ i ∈ Finset.range L, f i) (∑ i ∈ Finset.range L, g i) := by
  induction L with
  | zero => simpa using atom_zero p
  | succ L ih =>
    simp only [Finset.sum_range_succ, Nat.succ_mul]
    exact (ih (fun i hi => h i (by omega))).add (h L (by omega))

def size (m n L : ℕ) : ℕ := L*(((m-1)*n)^(L-1)*n)

theorem assemble (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (hP : Positive P) (hN : Positive N) (cP : P.card ≤ n) (cN : N.card ≤ n)
    (he : mass p (expand (m-1) P) = mass p N) (hn : N ≠ 0)
    (t f g : ℕ → ℝ) (h0 : t 0 = 0) (hL : t L = 0)
    (h : ∀ i < L, Model p n (scaleList (t (i+1)) P) (scaleList (t i) N) (f i) (g i))
    (hk : size m n L ≤ k) :
    (∑ i ∈ Finset.range L, f i) ≤ fixed m k p ^ p * ∑ i ∈ Finset.range L, g i := by
  let A := expand (m-1) P
  let R := layer A N L
  let c := mass p N ^ (L-1)
  have hc : 0 < c := pow_pos (mass_positive hN hn) _
  have hb : 0 < m-1 := by omega
  have ha := Positive.expand_pos hb hP
  have ca : A.card ≤ (m-1)*n := by
    rw [show A = _ from rfl, expand_card]
    exact Nat.mul_le_mul_left _ cP
  have cb : N.card ≤ (m-1)*n := cN.trans (Nat.le_mul_of_pos_left _ hb)
  have hs := model_sum p (((m-1)*n)^(L-1)*n)
    (fun i => prod (R i) (scaleList (t (i+1)) P))
    (fun i => prod (R i) (scaleList (t i) N))
    (fun i => c * f i) (fun i => c * g i) L
  have hmodel : ∀ i < L, Model p (((m-1)*n)^(L-1)*n)
      (prod (R i) (scaleList (t (i+1)) P)) (prod (R i) (scaleList (t i) N))
      (c * f i) (c * g i) := by
    intro i hi
    have hh := (h i hi).tensor (zero_lt_one.trans hp) (layer_pos ha hN L i)
    rw [layer_mass ha hN he rfl hi] at hh
    obtain ⟨l,hl,X,Y,hxy⟩ := hh
    exact ⟨l,hl.trans (Nat.mul_le_mul_right _ (layer_card ca cb hi)),X,Y,hxy⟩
  have hr := matched_bound hm hp hp' (hs hmodel) (chain_match (m-1) P N L t h0 hL) hk
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm (fixed m k p ^ p) c] at hr
  exact le_of_mul_le_mul_left hr hc

end Lee.Taper

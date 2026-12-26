import Lee.Assemble
import Lee.PieceSpec
import Lee.NumMix
import Lee.DenMix
import Lee.WeightSum
import Lee.Bump

/-!
Quantitative transfer from a positive pair to a finite Lee tuple.
A polynomial taper loses at most 4/L². The paired denominator estimate
uses the monotonicity of the (p-1)-st operator power.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Taper
open Lee.Pair Lee.Block Matrix
open scoped Matrix ComplexOrder
variable {n m k L : ℕ} {u v p : ℝ} {P N : Multiset ℝ}

theorem size_self (hm : 2 ≤ m) (hL : 2 ≤ L) (n : ℕ) : n ≤ size m n L := by
  by_cases hn : n = 0
  · simp [hn]
  have hb : 0 < m-1 := by omega
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.mul_pos hb (Nat.pos_of_ne_zero hn)) :
    0 < ((m-1)*n)^(L-1))).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < L))

theorem balanced (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : Model p n P N u v) (he : mass p (expand (m-1) P) = mass p N)
    (hL : 2 ≤ L) (hk : size m n L ≤ k) :
    (1 - 4/(L:ℝ)^2)*u ≤ fixed m k p ^ p * v := by
  have hp0 := zero_lt_one.trans hp
  have hb : 0 < m-1 := by omega
  obtain ⟨hP,hN,cP,cN,hu,hv⟩ := h.props hp0
  by_cases hn : N = 0
  · have hh : expand (m-1) P = N := by
      by_contra hne
      rw [hn] at he hne
      have hh := mass_positive (p:=p) (Positive.expand_pos hb hP) hne
      rw [he] at hh
      simp [mass] at hh
    exact (mul_le_of_le_one_left hu (sub_le_self 1 (by positivity))).trans
      (matched_bound hm hp hp' h hh ((size_self hm hL n).trans hk))
  obtain ⟨l,hl,X,Y,hx,hy,hpos,hneg,hnum,hden⟩ := h
  obtain ⟨D,hd,hd2,hsp⟩ := split_projection X Y hx hy
  let f := fun a b => fidelityPower p (piece D a b X) (piece D a b Y)
  let g := fun a b => spectralSum (fun x => x ^ p) (piece D a b Y)
  have hf : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2*((a+b)/2)^p*u ≤ f a b + f b a := by
    intro a b ha hb'
    rw [← hnum]
    exact num_mix hp hx hy hd hd2 ha hb'
  have hg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → g a b + g b a ≤ (a^p+b^p)*v := by
    intro a b ha hb'
    rw [← hden]
    exact den_mix hp hp' hy hd hd2 ha hb'
  let t := weight p L
  let F := fun i => f (t (i+1)) (t i)
  let G := fun i => g (t (i+1)) (t i)
  have hh (i : ℕ) (hi : i < L) :
      Model p n (scaleList (t (i+1)) P) (scaleList (t i) N) (F i) (G i) := by
    obtain ⟨hs,ht⟩ := hsp (t (i+1)) (t i) (weight_nonneg hi) (weight_nonneg hi.le)
    rw [hpos] at hs
    rw [hneg] at ht
    exact ⟨l,hl,_,_,piece_psd hx hd _ _,piece_psd hy hd _ _,hs,ht,rfl,rfl⟩
  have ha := assemble hm hp hp' hP hN cP cN he hn t F G
    (weight_zero hp L) (weight_end hp L) hh hk
  obtain ⟨h₁,h₂⟩ := weighted_sums (L:=L) hp hp' hu f g hf hg
  have hc := Real.rpow_nonneg (fixed_isLeast (show 1 ≤ m by omega) hp.le hp'.le k).1.1 p
  apply le_of_mul_le_mul_left _ (total_pos hL)
  rw [← mul_assoc, mul_comm (total L), mul_left_comm (total L)]
  exact (mul_le_mul_of_nonneg_right (gain_lower hL) hu).trans
    (h₁.trans (ha.trans (mul_le_mul_of_nonneg_left h₂ hc)))

/-- A feasible positive pair at order n transfers to the explicit order
`size m (n+1) L`, with relative loss at most 4/L² in the p-th power. -/
theorem transfer (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : Model p n P N u v) (hf : Feasible m p P N) (hv : 0 < v)
    (hL : 2 ≤ L) (hk : size m (n+1) L ≤ k) :
    (1 - 4/(L:ℝ)^2)*(u/v) ≤ fixed m k p ^ p := by
  obtain ⟨_,h',he⟩ := balance hm hp h hf
  rw [← mul_div_assoc, div_le_iff₀ hv]
  exact balanced hm hp hp' h' he hL hk

end Lee.Taper

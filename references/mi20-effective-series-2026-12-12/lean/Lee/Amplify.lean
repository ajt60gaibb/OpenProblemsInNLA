import Lee.Chain
import Lee.ModelTensor
import Lee.ModelMass
import Lee.Matched

/-!
Amplify a balanced pair to a neutral pair. The two unused lists at the
ends can be completed using scalar pairs. This costs one extra unit of
denominator in j+1 layers and avoids a matrix interpolation inequality.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Pair
open scoped ComplexOrder
variable {m n k b : ℕ} {u v p : ℝ} {P N : Multiset ℝ}

theorem matched_bound (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : Model p n P N u v) (he : expand (m-1) P = N) (hn : n ≤ k) :
    u ≤ fixed m k p ^ p * v := by
  obtain ⟨l,hl,X,Y,hx,hy,rfl,rfl,rfl,rfl⟩ := h
  have hh := matched_neutral hm (hx.isHermitian.sub hy.isHermitian) he
  have h0 := zero_lt_one.trans hp
  obtain ⟨A,ha,hb⟩ := Neutral.reverse h0 hx hy hh
  rw [← ha, ← hb]
  have hm' : 1 ≤ m := by omega
  have hc := (fixed_isLeast hm' hp.le hp'.le k).1.1
  rw [← Real.mul_rpow hc (den_nonneg p A)]
  apply Real.rpow_le_rpow (num_nonneg _ _) _ h0.le
  exact (fixed_bound hm' hp.le hp'.le A).trans
    (mul_le_mul_of_nonneg_right (fixed_mono hm' hp.le hp'.le (hl.trans hn)) (den_nonneg _ _))

/-- The order required by the rectangular array of mixed powers and two scalar lists. -/
def ampSize (b n j : ℕ) := (j+b+2)*(b*n)^(j+1)

theorem n_le_amp (hb : 1 ≤ b) (n j : ℕ) : n ≤ ampSize b n j := by
  have hh : n ≤ b*n := Nat.le_mul_of_pos_left _ hb
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 < b*n := (Nat.pos_of_ne_zero hn).trans_le hh
  exact hh.trans ((Nat.le_self_pow (by omega : j+1 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by omega)))

private theorem cast_list {S : Multiset ℝ} (hb : 0 < b) (hs : Positive S) :
    Positive (S.map fun x => (b:ℝ)*x) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  exact mul_pos (by positivity) (hs _ hy)

private theorem list_bound {d r s t j : ℕ}
    (hr : r ≤ (j+1)*(b*n)^j) (hs : s ≤ (b*n)^(j+1)) (ht : t ≤ (b*n)^(j+1))
    (hk : ampSize b n j ≤ d) : b*(r*n) + s + b*t ≤ d := by
  refine le_trans ?_ hk
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left b (Nat.mul_le_mul_right n hr)) hs)
    (Nat.mul_le_mul_left b ht)).trans ?_
  unfold ampSize
  apply le_of_eq
  ring

/-- After matching the two spectra, each of the j+1 layers contributes
the same numerator. The boundary correction costs at most one layer. -/
theorem balanced_bound (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : Model p n P N u v) (he : mass p (expand (m-1) P) = mass p N)
    (j : ℕ) (hk : ampSize (m-1) n j ≤ k) :
    ((j:ℝ)+1)*u ≤ fixed m k p ^ p * (((j:ℝ)+2)*v) := by
  have hb : 0 < m-1 := by omega
  have hm' : 1 ≤ m := by omega
  have h0 := zero_lt_one.trans hp
  obtain ⟨hP,hN,cP,cN,hu,hv⟩ := h.props h0
  have hc := Real.rpow_nonneg (fixed_isLeast hm' hp.le hp'.le k).1.1 p
  have hA := Positive.expand_pos hb hP
  by_cases hz : N = 0
  · have hh : expand (m-1) P = N := by
      by_contra hne
      rw [hz] at hne he
      have hh := mass_positive (p:=p) hA hne
      rw [he] at hh
      simp [mass] at hh
    have hh' := matched_bound hm hp hp' h hh ((n_le_amp hb n j).trans hk)
    nlinarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α:=ℝ) j), mul_nonneg hc hv]
  let b := m-1
  let w := mass p N
  have hw : 0 < w := mass_positive hN hz
  have ca : (expand b P).card ≤ b*n := by rw [expand_card]; exact Nat.mul_le_mul_left _ cP
  have cb : N.card ≤ b*n := cN.trans (Nat.le_mul_of_pos_left _ hb)
  obtain ⟨R,S,T,hr,hs,ht,eq,er,et,_,cr,cs,ct⟩ := chain hA hN he rfl ca cb j
  have hmain := ((h.tensor h0 hr).copies b).add (model_pos h0 (cast_list hb hs))
  have hall := hmain.add ((model_neg h0 ht).copies b)
  simp only [Multiset.card_map, add_zero, smul_zero, mul_zero] at hall
  have hmatch : expand b (b • prod R P + S.map (fun x => (b:ℝ)*x)) =
      b • prod R N + b • T := by
    rw [expand_add, expand_copies, unexpand hb, prod_comm R P, expand_prod,
      prod_comm R N, ← smul_add, ← smul_add, eq]
  have hbound := matched_bound hm hp hp' hall hmatch (list_bound cr cs ct hk)
  rw [er,et,pow_succ] at hbound
  have hn : w ≤ v := h.mass_le_den hp
  have hpref : 0 < (b:ℝ)*w^j := by have : 0 < b := hb; positivity
  apply le_of_mul_le_mul_left _ hpref
  calc
    _ = (b:ℝ) * ((((j:ℝ)+1)*w^j)*u) := by ring
    _ ≤ _ := hbound
    _ = ((b:ℝ)*w^j) * (fixed m k p ^ p * (((j:ℝ)+1)*v + w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hc) hpref.le

end Lee.Pair

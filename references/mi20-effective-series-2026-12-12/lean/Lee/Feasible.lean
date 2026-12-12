import Lee.ModelAdd
import Lee.ModelMass
import Lee.MultMass
import Lee.ModelAtom
import Lee.MultAlgebra

/-!
The two Gram matrices of the block rows provide a feasible pair at
order m n. Appending a positive scalar to the first matrix makes the
mass inequality an equality without changing the objective traces.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Neutral
open scoped Matrix ComplexOrder MatrixOrder
variable {m n : ℕ} {p u v : ℝ} {P N : Multiset ℝ}

def Feasible (m : ℕ) (p : ℝ) (P N : Multiset ℝ) : Prop :=
  mass p (expand (m-1) P) ≤ mass p N

theorem from_tuple (hm : 2 ≤ m) (hp : 1 < p) (A : Tuple m n) :
    ∃ P N : Multiset ℝ, Model p (m*n) P N (num p A ^ p) (den p A ^ p) ∧ Feasible m p P N := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨V,W,E,hn,hd,he,ho,hs,hq⟩ := rows A
  have hx := posSemidef_conjTranspose_mul_self V
  have hy := posSemidef_conjTranspose_mul_self W
  have h := model_of_pair p _ _ hx hy
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, row_fidelity hp0,
    row_den hp0, hn, hd] at h
  refine ⟨_,_,h,?_⟩
  have hg := major hm hp (hx.isHermitian.sub hy.isHermitian) ⟨E,he,ho,hs,hq⟩
  have hb : (0:ℝ) < (m:ℝ)-1 := by
    exact sub_pos.mpr (by exact_mod_cast hm)
  rw [Feasible, mass_expand p (show 0 < m-1 by omega), mass_pos_eq hp0, mass_neg_eq hp0,
    Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one, ← neg_sub (p:ℝ) 1, Real.rpow_neg hb.le]
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hb _)).mpr hg

theorem balance (hm : 2 ≤ m) (hp : 1 < p) (h : Model p n P N u v) (hf : Feasible m p P N) :
    ∃ P' : Multiset ℝ, Model p (n+1) P' N u v ∧ mass p (expand (m-1) P') = mass p N := by
  have hp0 := zero_lt_one.trans hp
  have hb : 0 < m-1 := by omega
  have hk : 0 < ((m-1:ℕ):ℝ)^(1-p) := by positivity
  unfold Feasible at hf
  rcases hf.eq_or_lt with he|hl
  · obtain ⟨k,hk,X,Y,hx,hy,hpos,hneg,hu,hv⟩ := h
    exact ⟨P,⟨k,hk.trans (Nat.le_succ n),X,Y,hx,hy,hpos,hneg,hu,hv⟩,he⟩
  let t := (mass p N - mass p (expand (m-1) P)) / ((m-1:ℕ):ℝ)^(1-p)
  have ht : 0 < t := div_pos (sub_pos.mpr hl) hk
  let x := t ^ p⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos ht _
  have hx' : x ^ p = t := Real.rpow_inv_rpow ht.le hp0.ne'
  refine ⟨P+{x}, ?_, ?_⟩
  · simpa only [add_zero] using h.add (atom_pos hp0 hx)
  · have hs : mass p {x} = t := by simp [mass, hx']
    rw [expand_add, mass_add, mass_expand p hb {x}, hs, show t = _ from rfl,
      mul_div_cancel₀ _ hk.ne', add_sub_cancel]

end Lee.Pair

import NLA.TR28.Restriction
import NLA.TR28.ZeroSum

/-! The finite support, its tight labeling, and its exact marginal sizes. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- All ordered support columns of the original Dicke tensor. -/
def DickeSupport {n : ℕ} (d : Fin n → ℕ) :=
  {x : TensorIndex (modeCount d) (Fin n) // dicke d x = 1}

instance {n : ℕ} (d : Fin n → ℕ) : Fintype (DickeSupport d) := by
  classical
  unfold DickeSupport
  infer_instance

instance {n : ℕ} (d : Fin n → ℕ) : Nonempty (DickeSupport d) := by
  obtain ⟨x, hx⟩ := exists_dicke_one d
  exact ⟨⟨x, hx⟩⟩

theorem support_count {n : ℕ} {d : Fin n → ℕ} (x : DickeSupport d) (a : Fin n) :
    (Finset.univ.filter fun i => x.val i = a).card = d a := by
  classical
  have hx : dicke d x.val = 1 := x.property
  unfold dicke at hx
  split_ifs at hx with h
  · exact h a
  · exact (zero_ne_one hx).elim

theorem sum_by_support_counts {n : ℕ} {d : Fin n → ℕ} {G : Type*} [AddCommMonoid G]
    (x : DickeSupport d) (f : Fin n → G) :
    (∑ i, f (x.val i)) = ∑ a, d a • f a := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ x.val f]
  exact Finset.sum_congr rfl (fun a _ => by simp [support_count])

private theorem support_of_reindex {n : ℕ} {d : Fin n → ℕ}
    (σ : Equiv.Perm (Fin (modeCount d))) (x : DickeSupport d) :
    dicke d (fun i => x.val (σ i)) = 1 := by
  classical
  unfold dicke
  apply if_pos
  intro a
  rw [Finset.card_filter]
  rw [Equiv.sum_comp σ (fun i => if x.val i = a then (1 : ℕ) else 0)]
  rw [← Finset.card_filter]
  exact support_count x a

/-- Every coordinate permutation gives an actual permutation of the full support. -/
def permuteSupport {n : ℕ} {d : Fin n → ℕ}
    (σ : Equiv.Perm (Fin (modeCount d))) : DickeSupport d ≃ DickeSupport d :=
  { toFun x := ⟨fun i => x.val (σ.symm i), support_of_reindex σ.symm x⟩
    invFun x := ⟨fun i => x.val (σ i), support_of_reindex σ x⟩
    left_inv x := Subtype.ext (funext fun i => congrArg x.val (σ.symm_apply_apply i))
    right_inv x := Subtype.ext (funext fun i => congrArg x.val (σ.apply_symm_apply i)) }

/-- Distinct integer labels centered so that every support column sums to zero. -/
def tightLabel {n : ℕ} (d : Fin n → ℕ) (a : Fin n) : ℤ :=
  (modeCount d : ℤ) * (a.val : ℤ) - ∑ b : Fin n, (d b : ℤ) * (b.val : ℤ)

theorem tightLabel_injective {n : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d) :
    Function.Injective (tightLabel d) := by
  intro a b h
  have hmul : (modeCount d : ℤ) * (a.val : ℤ) = (modeCount d : ℤ) * (b.val : ℤ) :=
    sub_left_injective h
  exact Fin.ext (Int.ofNat.inj (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne') hmul))

theorem sum_tightLabel_zero {n : ℕ} {d : Fin n → ℕ} (x : DickeSupport d) :
    (∑ i, tightLabel d (x.val i)) = 0 := by
  unfold tightLabel
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : (∑ i, ((x.val i).val : ℤ)) = ∑ b, (d b : ℤ) * (b.val : ℤ) := by
    simpa [nsmul_eq_mul] using sum_by_support_counts x (fun a => (a.val : ℤ))
  rw [hs, sub_self]

/-- Full support columns with a fixed letter in a fixed mode. -/
def supportFiber {n : ℕ} {d : Fin n → ℕ} (i : Fin (modeCount d)) (a : Fin n) :
    Finset (DickeSupport d) := by
  classical
  exact Finset.univ.filter (fun x => x.val i = a)

theorem mem_supportFiber {n : ℕ} {d : Fin n → ℕ} {i : Fin (modeCount d)} {a : Fin n}
    {x : DickeSupport d} : x ∈ supportFiber i a ↔ x.val i = a := by
  classical
  simp [supportFiber]

private theorem supportFiber_size_eq {n : ℕ} {d : Fin n → ℕ} (i j : Fin (modeCount d)) (a : Fin n) :
    (supportFiber i a).card = (supportFiber j a).card := by
  classical
  let σ := Equiv.swap i j
  let e : supportFiber i a ≃ supportFiber j a :=
    (permuteSupport σ).subtypeEquiv (fun x => by
      simp only [mem_supportFiber]
      change x.val i = a ↔ x.val (σ.symm j) = a
      simp [σ])
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- Symmetry gives the exact discrete marginal without a factorial formula. -/
theorem supportFiber_size {n : ℕ} {d : Fin n → ℕ} (j : Fin (modeCount d)) (a : Fin n) :
    modeCount d * (supportFiber j a).card = Fintype.card (DickeSupport d) * d a := by
  classical
  have he : (∑ i : Fin (modeCount d), (supportFiber (d := d) i a).card) = modeCount d * (supportFiber j a).card := by
    simp_rw [supportFiber_size_eq _ j a]
    simp
  rw [← he]
  unfold supportFiber
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h (x : DickeSupport d) : (∑ i, if x.val i = a then (1 : ℕ) else 0) = d a := by
    rw [← Finset.card_filter]
    exact support_count x a
  simp [h]

theorem supportFiber_card_pos {n : ℕ} {d : Fin n → ℕ} (j : Fin (modeCount d)) (a : Fin n)
    (hd : 0 < d a) : 0 < (supportFiber j a).card := by
  by_contra! h
  have hz : (supportFiber j a).card = 0 := by omega
  have hm := supportFiber_size j a
  rw [hz, mul_zero] at hm
  exact (Nat.mul_ne_zero (Fintype.card_ne_zero) hd.ne') hm.symm

end NLA.TR28

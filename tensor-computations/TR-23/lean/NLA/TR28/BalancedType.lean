import Mathlib
import TR28.Counting

/-! A polynomial-loss balanced-type count using cyclic relabeling. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

private theorem fullTypeCount_le {t : ℕ} (w : Fin t → Ω) (a : Ω) :
    TR28.fullTypeCount w a ≤ t := by
  classical
  rw [TR28.fullTypeCount]
  simpa using (Finset.card_le_univ (Finset.univ.filter fun j : Fin t => w j = a))

private def histogram {t : ℕ} (w : Fin t → Ω) : Ω → Fin (t + 1) :=
  fun a => ⟨TR28.fullTypeCount w a, Nat.lt_succ_of_le (fullTypeCount_le w a)⟩

private def histogramFiber {t : ℕ} (h : Ω → Fin (t + 1)) : Finset (Fin t → Ω) := by
  classical
  exact Finset.univ.filter (fun w => histogram w = h)

private theorem exists_large_histogram (t : ℕ) :
    ∃ h : Ω → Fin (t + 1),
      Fintype.card Ω ^ t ≤ (t + 1) ^ Fintype.card Ω * (histogramFiber h).card := by
  classical
  let b := Fintype.card Ω
  obtain ⟨h, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Ω → Fin (t + 1)))
      (fun H => (histogramFiber H).card) ⟨fun _ => 0, Finset.mem_univ _⟩
  refine ⟨h, ?_⟩
  have hsum : (∑ H : Ω → Fin (t + 1), (histogramFiber H).card) = b ^ t := by
    have hp := Finset.sum_fiberwise (Finset.univ : Finset (Fin t → Ω))
      (fun w => histogram w) (fun _ => (1 : ℕ))
    simpa [histogramFiber, b] using hp
  calc
    _ = ∑ H : Ω → Fin (t + 1), (histogramFiber H).card := hsum.symm
    _ ≤ ∑ _H : Ω → Fin (t + 1), (histogramFiber h).card := by
      apply Finset.sum_le_sum
      exact fun H hH => hmax H hH
    _ = _ := by simp

/-- The full joint-type class where each letter occurs t times in a word of length M⋅t. -/
def balancedSet (Ω : Type*) [Fintype Ω] (t : ℕ) :
    Finset (Fin (Fintype.card Ω * t) → Ω) := by
  classical
  exact Finset.univ.filter (fun w => TR28.balancedFullType w t)

theorem mem_balancedSet {t : ℕ} {w : Fin (Fintype.card Ω * t) → Ω} :
    w ∈ balancedSet Ω t ↔ TR28.balancedFullType w t := by
  classical
  simp [balancedSet]

private theorem fiber_power_le_balanced {t : ℕ} (bpos : 0 < Fintype.card Ω)
    (h : Ω → Fin (t + 1)) :
    (histogramFiber h).card ^ Fintype.card Ω ≤ (balancedSet Ω t).card := by
  classical
  let b := Fintype.card Ω
  let : NeZero b := ⟨bpos.ne'⟩
  let e : Ω ≃ ZMod b := Fintype.equivOfCardEq (by rw [ZMod.card])
  let shift (p : Ω) : Ω ≃ Ω := (e.trans (Equiv.addLeft (e p))).trans e.symm
  let back (a : Ω) : Ω ≃ Ω := e.trans ((Equiv.subLeft (e a)).trans e.symm)
  have hback (a p : Ω) : (shift p).symm a = back a p := by
    apply e.injective
    simp [shift, back, sub_eq_add_neg, add_comm]
  let loc : Fin (b * t) ≃ Ω × Fin t := finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Fintype.equivFin Ω).symm (Equiv.refl _))
  let pack (xs : Ω → histogramFiber h) (i : Fin (b * t)) : Ω :=
    shift (loc i).1 ((xs (loc i).1).val (loc i).2)
  have hhist (xs : Ω → histogramFiber h) (p a : Ω) :
      TR28.fullTypeCount (xs p).val a = (h a : ℕ) := by
    have hh : histogram (xs p).val = h := by
      have he := (xs p).property
      simpa [histogramFiber] using he
    exact congrArg Fin.val (congrFun hh a)
  have hcount (xs : Ω → histogramFiber h) (a : Ω) :
      TR28.fullTypeCount (pack xs) a = t := by
    have hp : (∑ s, (h s : ℕ)) = t := by
      have hz (s) : (h s : ℕ) = (Finset.univ.filter fun j => (xs a).val j = s).card :=
        (hhist xs a s).symm
      simp_rw [hz]
      simpa using Finset.sum_fiberwise (Finset.univ : Finset (Fin t)) ((xs a).val) (fun _ => (1 : ℕ))
    unfold TR28.fullTypeCount
    rw [Finset.card_filter, ← loc.symm.sum_comp, Fintype.sum_prod_type]
    have hinner (p : Ω) :
        (∑ j : Fin t, if pack xs (loc.symm (p, j)) = a then 1 else 0) =
          (h (back a p) : ℕ) := by
      have htoggle (j : Fin t) :
          pack xs (loc.symm (p, j)) = a ↔ (xs p).val j = back a p := by
        simp only [pack, Equiv.apply_symm_apply]
        rw [← hback a p]
        exact (shift p).eq_symm_apply.symm
      simp only [htoggle]
      rw [← hhist xs p (back a p)]
      exact (Finset.card_filter _ _).symm
    simp_rw [hinner]
    rw [(back a).sum_comp (fun s => (h s : ℕ))]
    exact hp
  let f (xs : Ω → histogramFiber h) : balancedSet Ω t :=
    ⟨pack xs, mem_balancedSet.mpr (hcount xs)⟩
  have hf : Function.Injective f := by
    intro xs ys hh
    funext p
    apply Subtype.ext
    funext j
    have he := congrFun (congrArg Subtype.val hh) (loc.symm (p, j))
    exact (shift p).injective (by simpa [f, pack] using he)
  simpa only [Fintype.card_fun, Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- This estimate loses only a polynomial in t for each fixed alphabet. -/
theorem balancedSet_card_lower (bpos : 0 < Fintype.card Ω) (t : ℕ) :
    Fintype.card Ω ^ (Fintype.card Ω * t) ≤
      (t + 1) ^ (Fintype.card Ω * Fintype.card Ω) * (balancedSet Ω t).card := by
  obtain ⟨h, hh⟩ := exists_large_histogram (Ω := Ω) t
  have hpow := Nat.pow_le_pow_left hh (Fintype.card Ω)
  rw [Nat.mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t] at hpow
  exact hpow.trans (Nat.mul_le_mul_left _ (fiber_power_le_balanced bpos h))

end NLA.TR28

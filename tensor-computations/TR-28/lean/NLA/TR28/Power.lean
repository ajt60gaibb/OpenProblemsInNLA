import NLA.TR28.Restriction

/-! Product restrictions preserve the grouping of corresponding modes. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- Split a word into its two consecutive coordinate blocks. -/
def wordSplit (n N M : ℕ) : Word n (N + M) ≃ Word n N × Word n M :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private def tensorSplit (k n N M : ℕ) : TensorIndex k (Word n (N + M)) ≃
    TensorIndex k (Word n N) × TensorIndex k (Word n M) :=
  { toFun x := (fun i => (wordSplit n N M (x i)).1, fun i => (wordSplit n N M (x i)).2)
    invFun x i := (wordSplit n N M).symm (x.1 i, x.2 i)
    left_inv x := funext fun i => (wordSplit n N M).symm_apply_apply (x i)
    right_inv x := Prod.ext
      (funext fun i => congrArg Prod.fst ((wordSplit n N M).apply_symm_apply (x.1 i, x.2 i)))
      (funext fun i => congrArg Prod.snd ((wordSplit n N M).apply_symm_apply (x.1 i, x.2 i))) }

private theorem dickePower_add {n N M : ℕ} {d : Fin n → ℕ}
    (x : TensorIndex (modeCount d) (Word n (N + M))) :
    dickePower d (N + M) x = dickePower d N (tensorSplit (modeCount d) n N M x).1 *
      dickePower d M (tensorSplit (modeCount d) n N M x).2 := by
  unfold dickePower
  rw [← finSumFinEquiv.prod_comp (fun j => dicke d (fun i => x i j)), Fintype.prod_sum_type]
  rfl

private theorem diagonal_mul {k q r : ℕ} (i : Fin k) (y : TensorIndex k (Fin (q * r))) :
    diagonal k (q * r) y =
      diagonal k q (fun j => (finProdFinEquiv.symm (y j)).1) *
      diagonal k r (fun j => (finProdFinEquiv.symm (y j)).2) := by
  rw [diagonal_eq i, diagonal_eq i, diagonal_eq i]
  have ht : (∀ j, y j = y i) ↔
      (∀ j, (finProdFinEquiv.symm (y j)).1 = (finProdFinEquiv.symm (y i)).1) ∧
      (∀ j, (finProdFinEquiv.symm (y j)).2 = (finProdFinEquiv.symm (y i)).2) := by
    constructor
    · intro h
      exact ⟨fun j => congrArg (fun z => (finProdFinEquiv.symm z).1) (h j),
        fun j => congrArg (fun z => (finProdFinEquiv.symm z).2) (h j)⟩
    · rintro ⟨h₁, h₂⟩ j
      exact finProdFinEquiv.symm.injective (Prod.ext (h₁ j) (h₂ j))
  simp only [ht]
  split_ifs <;> simp_all

/-- Exact restrictions multiply when the copies are concatenated within each mode. -/
theorem canRestrict_mul {n N M q r : ℕ} {d : Fin n → ℕ} (i : Fin (modeCount d))
    (h : CanRestrict d N q) (h' : CanRestrict d M r) : CanRestrict d (N + M) (q * r) := by
  classical
  obtain ⟨L, hL⟩ := h
  obtain ⟨R, hR⟩ := h'
  let E := tensorSplit (modeCount d) n N M
  let V (j : Fin (modeCount d)) : Matrix (Fin (q * r)) (Word n (N + M)) ℂ := fun a w =>
    L j (finProdFinEquiv.symm a).1 (wordSplit n N M w).1 *
      R j (finProdFinEquiv.symm a).2 (wordSplit n N M w).2
  refine ⟨V, fun y => ?_⟩
  let a (j : Fin (modeCount d)) := (finProdFinEquiv.symm (y j)).1
  let b (j : Fin (modeCount d)) := (finProdFinEquiv.symm (y j)).2
  let f (x : TensorIndex (modeCount d) (Word n N)) := dickePower d N x * ∏ j, L j (a j) (x j)
  let g (x : TensorIndex (modeCount d) (Word n M)) := dickePower d M x * ∏ j, R j (b j) (x j)
  have hsep (x : TensorIndex (modeCount d) (Word n (N + M))) :
      dickePower d (N + M) x * (∏ j, V j (y j) (x j)) = f (E x).1 * g (E x).2 := by
    rw [dickePower_add]
    simp only [V, Finset.prod_mul_distrib, f, g, E, a, b, tensorSplit, Equiv.coe_fn_mk]
    ac_rfl
  have hsum :
      mapCoefficients (dickePower d (N + M)) V y =
        mapCoefficients (dickePower d N) L a * mapCoefficients (dickePower d M) R b := by
    unfold mapCoefficients
    simp_rw [hsep]
    rw [E.sum_comp (fun x => f x.1 * g x.2), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_mul _ _ _).symm
  rw [hsum, hL, hR, diagonal_mul i]

/-- The natural subrank sequence is supermultiplicative. -/
theorem subrank_mul_le_add {n : ℕ} (d : Fin n → ℕ) (hk : 2 ≤ modeCount d) (N M : ℕ) :
    subrank d N * subrank d M ≤ subrank d (N + M) :=
  (subrank_isGreatest d hk (N + M)).2
    (canRestrict_mul ⟨0, by omega⟩ (subrank_isGreatest d hk N).1 (subrank_isGreatest d hk M).1)

end NLA.TR28

import NLA.TR23.ThreeRank

namespace NLA.TR23.ThreeRank

open scoped BigOperators Polynomial

noncomputable section

def evalTensor {A : Type*} (F : A → A → A → Polynomial ℂ) (t : ℂ) : Tensor3 A :=
  fun x y z => (F x y z).eval t

private def polyPower {A : Type*} (F : A → A → A → Polynomial ℂ) (N : ℕ) :
    (Fin N → A) → (Fin N → A) → (Fin N → A) → Polynomial ℂ :=
  fun x y z => ∏ i, F (x i) (y i) (z i)

theorem evalTensor_polyPower {A : Type*} (F : A → A → A → Polynomial ℂ) (t : ℂ) (N : ℕ) :
    evalTensor (polyPower F N) t = power (evalTensor F t) N := by
  ext x y z
  simp [evalTensor, polyPower, power, Polynomial.eval_prod]

private theorem polyPower_degree {A : Type*} {F : A → A → A → Polynomial ℂ} {d : ℕ} (N : ℕ)
    (hF : ∀ x y z, (F x y z).natDegree ≤ d) (x y z : Fin N → A) :
    (polyPower F N x y z).natDegree ≤ N*d := by
  calc
    _ ≤ ∑ i : Fin N, (F (x i) (y i) (z i)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin N, d := Finset.sum_le_sum fun _ _ => hF _ _ _
    _ = _ := by simp

/-- Extracting the constant tensor from a bounded-degree family costs one
sample per possible degree, and all sample parameters can be nonzero. -/
theorem rank_eval_zero_of_nonzero {A : Type*} {F : A → A → A → Polynomial ℂ} {d r : ℕ}
    (hF : ∀ x y z, (F x y z).natDegree ≤ d)
    (h : ∀ t : ℂ, t ≠ 0 → RankLE (evalTensor F t) r) :
    RankLE (evalTensor F 0) ((d+1)*r) := by
  let node (i : Fin (d+1)) : ℂ := (i.val : ℂ) + 1
  let weight (i : Fin (d+1)) : ℂ := (Lagrange.basis Finset.univ node i).eval 0
  have hnode : Function.Injective node := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel h
  have hne (i : Fin (d+1)) : node i ≠ 0 := by
    change (i.val : ℂ) + 1 ≠ 0
    exact_mod_cast (Nat.succ_ne_zero i.val)
  have he : evalTensor F 0 =
      (fun x y z => ∑ i : Fin (d+1), weight i * evalTensor F (node i) x y z) := by
    funext x y z
    have hp : (F x y z).degree < (Finset.univ : Finset (Fin (d+1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hF _ _ _)))
    have hq := Lagrange.eq_interpolate (f := F x y z) hnode.injOn hp
    have hh := congrArg (Polynomial.eval (0 : ℂ)) hq
    simpa only [evalTensor, weight, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, mul_comm] using hh
  rw [he]
  simpa only [Fintype.card_fin] using rank_of_scaled_sum (fun i => h (node i) (hne i)) weight

theorem power_rank_const_of_samples {A : Type*} {F : A → A → A → Polynomial ℂ} {d r : ℕ}
    (N : ℕ) (hF : ∀ x y z, (F x y z).natDegree ≤ d)
    (h : ∀ t : ℂ, t ≠ 0 → RankLE (power (evalTensor F t) N) r) :
    RankLE (power (evalTensor F 0) N) ((N*d+1)*r) := by
  rw [← evalTensor_polyPower]
  refine rank_eval_zero_of_nonzero (polyPower_degree N hF) ?_
  intro t ht
  rw [evalTensor_polyPower]
  exact h t ht

theorem power_rank_eval_zero_of_nonzero {A : Type*} {F : A → A → A → Polynomial ℂ} {d r : ℕ}
    (N : ℕ) (hF : ∀ x y z, (F x y z).natDegree ≤ d)
    (h : ∀ t : ℂ, t ≠ 0 → RankLE (evalTensor F t) r) :
    RankLE (power (evalTensor F 0) N) ((N*d+1)*r^N) := by
  rw [← evalTensor_polyPower]
  refine rank_eval_zero_of_nonzero (polyPower_degree N hF) ?_
  intro t ht
  rw [evalTensor_polyPower]
  exact power_rank_le (h t ht) N

end

end NLA.TR23.ThreeRank

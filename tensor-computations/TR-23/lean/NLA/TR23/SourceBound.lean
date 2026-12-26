import NLA.TR23.ExchangeBridge
import NLA.TR23.CWPairing
import TR23.CWIdentity

namespace NLA.TR23

open scoped BigOperators Polynomial
open _root_.TR23.Exchange
open _root_.TR23 (cw8 cwSum cwRegular cwRemainder cwCertificate cwFamily cwVector cwScalar CWCoord)
open ThreeRank (Tensor3 RankLE contract evalTensor)

noncomputable section

def cwPolynomial (i j k : CWCoord) : Polynomial ℂ :=
  Polynomial.C (cw8 i j k : ℂ) + Polynomial.X * Polynomial.C (cwRemainder i j k : ℂ) -
    Polynomial.X ^ 3 * Polynomial.C ((cwSum i : ℂ) * (cwSum j : ℂ) * (cwSum k : ℂ))

theorem cwPolynomial_degree (i j k : CWCoord) : (cwPolynomial i j k).natDegree ≤ 3 := by
  unfold cwPolynomial
  apply Polynomial.natDegree_sub_le_of_le (m := 3) (n := 3)
  · apply Polynomial.natDegree_add_le_of_le (m := 3) (n := 3)
    · simp
    · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
  · exact (Polynomial.natDegree_mul_le ..).trans (by
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_C, add_zero, le_refl])

theorem cwPolynomial_eval (t : ℂ) : evalTensor cwPolynomial t = cwRegular t := by
  funext i j k
  simp [evalTensor, cwPolynomial, cwRegular]
  ring

theorem cwPolynomial_zero : evalTensor cwPolynomial 0 = cwRankTensor := by
  rw [cwPolynomial_eval]
  exact funext fun i => funext fun j => funext fun k => cwCertificate.constant_term i j k

theorem cwPolynomial_nonzero (t : ℂ) (ht : t ≠ 0) : RankLE (evalTensor cwPolynomial t) 10 := by
  rw [cwPolynomial_eval]
  refine ⟨fun r i => cwScalar t r * cwVector t r i, cwVector t, cwVector t, ?_⟩
  intro i j k
  exact (cwCertificate.identity t ht i j k).symm

def cwAuxPolynomial (x y z : Aux) : Polynomial ℂ :=
  ∑ i : CWCoord, ∑ j : CWCoord, ∑ k : CWCoord,
    Polynomial.C (32 * cwAuxMatrix x i * cwAuxMatrix y j * cwAuxMatrix z k) * cwPolynomial i j k

theorem cwAuxPolynomial_degree (x y z : Aux) : (cwAuxPolynomial x y z).natDegree ≤ 3 := by
  unfold cwAuxPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (cwPolynomial_degree i j k)

theorem cwAuxPolynomial_eval (t : ℂ) :
    evalTensor cwAuxPolynomial t =
      ThreeRank.scale 32 (contract cwAuxMatrix (evalTensor cwPolynomial t)) := by
  funext x y z
  simp only [evalTensor, ThreeRank.scale, cwAuxPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, contract, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem cwAuxPolynomial_zero : evalTensor cwAuxPolynomial 0 = ThreeRank.scale 64 (auxPaired (R := ℂ)) := by
  rw [cwAuxPolynomial_eval, cwPolynomial_zero, cw_paired_contract]
  ext x y z
  simp [ThreeRank.scale]
  ring

def sourcePolynomial : SourceCoord → SourceCoord → SourceCoord → Polynomial ℂ
  | .inl x, .inl y, .inl z => Polynomial.C (ThreeRank.diagonal Group64 x y z)
  | .inr x, .inr y, .inr z => cwAuxPolynomial x y z
  | _, _, _ => 0

theorem sourcePolynomial_degree : ∀ x y z, (sourcePolynomial x y z).natDegree ≤ 3 := by
  rintro (x|x) (y|y) (z|z)
  all_goals simp [sourcePolynomial, cwAuxPolynomial_degree]

theorem sourcePolynomial_eval (t : ℂ) :
    evalTensor sourcePolynomial t = ThreeRank.directSum (ThreeRank.diagonal Group64)
      (evalTensor cwAuxPolynomial t) := by
  funext x y z
  cases x <;> cases y <;> cases z <;> simp [sourcePolynomial, ThreeRank.directSum, evalTensor]

theorem sourcePolynomial_zero : evalTensor sourcePolynomial 0 = exchangeSource := by
  rw [sourcePolynomial_eval, cwAuxPolynomial_zero]
  funext x y z
  rcases x with x|(_|x) <;> rcases y with y|(_|y) <;> rcases z with z|(_|z) <;>
    simp [ThreeRank.directSum, ThreeRank.diagonal, ThreeRank.scale, exchangeSource, sourceCoefficient,
      auxPaired, apply_ite]

theorem sourcePolynomial_nonzero (t : ℂ) (ht : t ≠ 0) : RankLE (evalTensor sourcePolynomial t) 74 := by
  rw [sourcePolynomial_eval, cwAuxPolynomial_eval]
  have hD : RankLE (ThreeRank.diagonal Group64) 64 := by
    rw [← finite_group_card]
    exact ThreeRank.rank_diagonal Group64
  exact ThreeRank.rank_directSum hD (ThreeRank.rank_scale (ThreeRank.rank_contract
    (cwPolynomial_nonzero t ht) cwAuxMatrix))

/-- Fully checked power-rank estimate for the exact finite exchange target. -/
theorem exchange_target_rank_bound (N : ℕ) :
    RankLE (ThreeRank.power exchangeTarget N) ((N*3+1)*((N*3+1)*74^N)) := by
  apply exchange_power_bound
  rw [← sourcePolynomial_zero]
  exact ThreeRank.power_rank_eval_zero_of_nonzero N sourcePolynomial_degree sourcePolynomial_nonzero

end

end NLA.TR23

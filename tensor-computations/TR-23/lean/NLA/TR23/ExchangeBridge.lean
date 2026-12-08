import NLA.TR23.Interpolation
import TR23.Exchange

namespace NLA.TR23

open scoped BigOperators Polynomial
open _root_.TR23.Exchange
open ThreeRank (Tensor3 RankLE contract evalTensor)

noncomputable section

def exchangeSource : Tensor3 SourceCoord :=
  fun x y z => (sourceCoefficient x y z : ℂ)

def exchangeTarget : Tensor3 TargetCoord :=
  fun x y z => (targetCoefficient x y z : ℂ)

def exchangeDegree (x y z : TargetCoord) : ℤ :=
  rowDegree x + rowDegree y + rowDegree z

def exchangePoly (x y z : TargetCoord) : Polynomial ℂ :=
  Polynomial.C ((contraction x y z : ℂ) / 64) * Polynomial.X ^ (exchangeDegree x y z).toNat

def exchangeMap (t : ℂ) (x : TargetCoord) (i : SourceCoord) : ℂ :=
  (rowMap x i : ℂ) * t ^ rowDegree x

theorem exchangePoly_degree (x y z : TargetCoord) : (exchangePoly x y z).natDegree ≤ 3 := by
  unfold exchangePoly
  have hd : (exchangeDegree x y z).toNat ≤ 3 :=
    Int.toNat_le.mpr (degree_sum_le_three x y z)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rwa [Polynomial.natDegree_X_pow])

theorem exchangePoly_zero : evalTensor exchangePoly 0 = exchangeTarget := by
  funext x y z
  by_cases he : exchangeDegree x y z = 0
  · have hc := constant_coefficient x y z
    have he' : 0 = rowDegree x + rowDegree y + rowDegree z := he.symm
    simp only [laurentCoefficient, he', if_true] at hc
    have hc' : (contraction x y z : ℂ) = 64 * (targetCoefficient x y z : ℂ) := by exact_mod_cast hc
    simp [evalTensor, exchangePoly, he, exchangeTarget, hc']
  · have hc := constant_coefficient x y z
    have he' : 0 ≠ rowDegree x + rowDegree y + rowDegree z := Ne.symm he
    simp only [laurentCoefficient, he', if_false] at hc
    have htarget : targetCoefficient x y z = 0 := by omega
    change (exchangePoly x y z).eval 0 = _
    by_cases hn : exchangeDegree x y z < 0
    · have hzero := contraction_negative x y z hn
      simp [exchangePoly, exchangeTarget, htarget, hzero]
    · have hp : (exchangeDegree x y z).toNat ≠ 0 := by omega
      simp [exchangePoly, exchangeTarget, htarget, zero_pow hp]

private theorem exchange_contract (t : ℂ) (ht : t ≠ 0) (x y z : TargetCoord) :
    contract (exchangeMap t) exchangeSource x y z =
      (contraction x y z : ℂ) * t ^ exchangeDegree x y z := by
  have he (i j k : SourceCoord) :
      exchangeSource i j k * exchangeMap t x i * exchangeMap t y j * exchangeMap t z k =
        (exchangeSource i j k * (rowMap x i : ℂ) * (rowMap y j : ℂ) * (rowMap z k : ℂ))
          * t ^ exchangeDegree x y z := by
    simp only [exchangeMap, exchangeDegree, zpow_add₀ ht]
    ring
  simp only [contract, he]
  simp only [← Finset.sum_mul, exchangeSource, contraction]
  push_cast
  rfl

theorem exchangePoly_nonzero (t : ℂ) (ht : t ≠ 0) :
    evalTensor exchangePoly t = ThreeRank.scale (64 : ℂ)⁻¹ (contract (exchangeMap t) exchangeSource) := by
  funext x y z
  simp only [ThreeRank.scale, exchange_contract t ht, evalTensor, exchangePoly, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hd : 0 ≤ exchangeDegree x y z
  · rw [← zpow_natCast, Int.toNat_of_nonneg hd]
    ring
  · have hzero := contraction_negative x y z (lt_of_not_ge hd)
    simp [hzero]

/-- The finite Laurent certificate gives a polynomial-factor rank comparison
for all powers of its exact source and target tensors. -/
theorem exchange_power_bound {N r : ℕ} (h : RankLE (ThreeRank.power exchangeSource N) r) :
    RankLE (ThreeRank.power exchangeTarget N) ((N*3+1)*r) := by
  rw [← exchangePoly_zero]
  apply ThreeRank.power_rank_const_of_samples N exchangePoly_degree
  intro t ht
  rw [exchangePoly_nonzero t ht, ThreeRank.power_scale, ThreeRank.power_contract]
  exact ThreeRank.rank_scale (ThreeRank.rank_contract h _)

end

end NLA.TR23

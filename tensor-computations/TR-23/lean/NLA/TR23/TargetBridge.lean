import NLA.TR23.ThreeRank
import NLA.TR23.RankWitness
import TR23.Exchange

namespace NLA.TR23

open scoped BigOperators
open _root_.TR23.Exchange
open ThreeRank (Tensor3 RankLE)

noncomputable section

def mainBlock : Tensor3 MainCoord :=
  fun a b c => ∏ j : Fin 3, (permutationCoefficient (mainDigits a j) (mainDigits b j) (mainDigits c j) : ℂ)

def auxiliaryBlock : Tensor3 TightCoord :=
  fun a b c => (tightCoefficient a b c : ℂ)

theorem exchangeTarget_decomposition :
    ThreeRank.directSum mainBlock auxiliaryBlock = fun x y z => (targetCoefficient x y z : ℂ) := by
  funext x y z
  cases x <;> cases y <;> cases z <;>
    simp [ThreeRank.directSum, targetCoefficient, mainBlock, auxiliaryBlock]

def perm3 : Tensor3 (Fin 3) := fun i j k => (permutationCoefficient i j k : ℂ)

theorem xWitness_factor (i j k : Fin 3) (d : Fin 2) :
    xWitness (i,j,k,d) = perm3 i j k * (if d = 0 then 1 else 0) := by
  have h : _root_.TR23.Geometry.decode (_root_.TR23.Geometry.encode i j k) = (i,j,k) := by
    simp [_root_.TR23.Geometry.decode, _root_.TR23.Geometry.encode]
  by_cases hd : d = 0
  · simp [xWitness, intoWitness, _root_.TR23.Geometry.x, hd, perm3,
      _root_.TR23.Geometry.P, h, permutationCoefficient, and_comm]
  · simp [xWitness, intoWitness, _root_.TR23.Geometry.x, hd]

theorem rank_xWitness_power {N r : ℕ} (h : RankLE (ThreeRank.power perm3 N) r) :
    HasRankLE (power xWitness N) r := by
  obtain ⟨a,b,c,he⟩ := h
  refine ⟨a,b,c,fun _ w => ∏ j, if w j = 0 then 1 else 0,fun u => ?_⟩
  simp only [power, xWitness_factor, Finset.prod_mul_distrib]
  change ThreeRank.power perm3 N u.1 u.2.1 u.2.2.1 * _ = _
  rw [he, Finset.sum_mul]

def digitsEquiv : MainCoord ≃ (Fin 3 → Fin 3) :=
  Equiv.ofBijective mainDigits finite_digit_bijection

private def indexEquiv (k N : ℕ) : (Fin N × Fin k × Fin 3) ≃ Fin (3*k*N) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, mul_comm, mul_left_comm])

def regroupMain (k N : ℕ) (u : Fin (3*k*N) → Fin 3)
    (i : Fin N) (j : Fin k) : MainCoord :=
  digitsEquiv.symm (fun l => u (indexEquiv k N (i,j,l)))

theorem regroupMain_rank {k N r : ℕ}
    (h : RankLE (ThreeRank.power (ThreeRank.power mainBlock k) N) r) :
    RankLE (ThreeRank.power perm3 (3*k*N)) r := by
  convert ThreeRank.rank_precomp h (regroupMain k N) (regroupMain k N) (regroupMain k N) using 1
  funext x y z
  have hd (u : Fin (3*k*N) → Fin 3) (i j l) :
      mainDigits (regroupMain k N u i j) l = u (indexEquiv k N (i,j,l)) :=
    congrFun (digitsEquiv.apply_symm_apply _) _
  let f (i : Fin (3 * k * N)) : ℂ := perm3 (x i) (y i) (z i)
  simp only [ThreeRank.power, mainBlock, hd]
  change (∏ i, f i) = ∏ i : Fin N, ∏ j : Fin k, ∏ l : Fin 3, f (indexEquiv k N (i, j, l))
  rw [← (indexEquiv k N).prod_comp f, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ ↦
    Fintype.prod_prod_type (f := fun p : Fin k × Fin 3 ↦ f (indexEquiv k N (i, p)))

theorem xWitness_mem_of_grouped_rank {k N r : ℕ} (hk : 0 < k) (hN : 0 < N)
    (h : RankLE (ThreeRank.power (ThreeRank.power mainBlock k) N) r)
    (hr : (r : ℝ) ≤ (62 : ℝ) ^ (k*N)) : xWitness ∈ sublevel cutoff := by
  refine mem_sublevel_of_power_rank_le (by positivity : 0 < 3*k*N)
    (rank_xWitness_power (regroupMain_rank h)) ?_
  have hh : ((62 : ℝ) ^ (k*N : ℕ)) ^ ((1 : ℝ) / ((3*k*N : ℕ) : ℝ)) = cutoff := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 62)]
    unfold cutoff
    congr 1
    push_cast
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  rw [← hh]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)

end

end NLA.TR23

import Target
import OAI.LinearAlgebra.SpectralBooks.ExactExponent

open Filter
open OAI.LinearAlgebra.SpectralBooks

namespace NLA.AC05

theorem witness_rank_limit : HasRankLimit witness ((2 : ℝ) ^ ((9 : ℝ) / 4)) := by
  have h := tendsto_tensorRank_power_root (matrixTensor ℂ 2 2 2)
  rw [square_asymptoticRank_eq_rpow_formalOmega ℂ (n := 2) (by decide), square_exponent] at h
  exact h

theorem not_originalConjecture : ¬ OriginalConjecture := by
  intro h
  have hdim : Fintype.card Pair = 4 := by simp [Pair]
  have hpositive : 0 < Fintype.card Pair := by rw [hdim]; decide
  have hlimit : HasRankLimit witness (4 : ℝ) := by
    simpa only [hdim, Nat.cast_ofNat] using h Pair hpositive witness witness_concise witness_tight
  have heq := tendsto_nhds_unique hlimit witness_rank_limit
  have hlt : (4 : ℝ) < (2 : ℝ) ^ ((9 : ℝ) / 4) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num [Real.rpow_two]
      _ < (2 : ℝ) ^ ((9 : ℝ) / 4) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  exact (ne_of_lt hlt) heq

#print axioms NLA.AC05.witness_rank_limit
#print axioms NLA.AC05.not_originalConjecture

end NLA.AC05

import Coordinates
import OAI.LinearAlgebra.SpectralBooks.RankLimit

open Filter
open scoped Topology
open OAI.MatrixMultiplication.Foundation
open OAI.LinearAlgebra.SpectralBooks

namespace NLA.AC05

/-- The limit of the exact complex rank of grouped tensor powers, with the
usual reciprocal exponent. The value at zero is immaterial to the limit. -/
def HasRankLimit {I : Type*} [Fintype I] (T : Coefficients I) (value : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹))
    atTop (𝓝 value)

/-- Every positive-dimensional complex concise tight tensor has asymptotic
rank equal to its common factor dimension. -/
def OriginalConjecture : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], 0 < Fintype.card I →
    ∀ T : Coefficients I, Concise T → Tight T → HasRankLimit T (Fintype.card I : ℝ)

end NLA.AC05

import Lee.WpPoly
import Lee.WpCS
import Lee.WpLine
import Lee.WpMix

/-! Logarithmic sums of squares give positive semidefinite curvature.
The homogeneous degree cancels the diagonal commutator term. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open scoped ContDiff ComplexConjugate

structure ValidLog (n : ℕ) (u : X → ℝ) : Prop where
  smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ u z
  equiv : Equiv 0 (cplx u)
  curved : Curved n u

theorem logsum_valid {ι : Type} [Fintype ι] {n : ℕ} (f : ι → F)
    (hf : ∀ i, Good n (f i)) (he : ∀ i, Equiv n (f i))
    (hpos : ∀ z ∈ U, 0 < sumSq f z) : ValidLog n (fun z => Real.log (sumSq f z)) := by
  constructor
  · intro z hz
    exact (sumSq_smooth (fun i => (hf i).smooth)).contDiffAt.log (hpos z hz).ne'
  · intro a b ha hb z hz
    simp only [cplx, sumSq_equiv he a b ha hb z hz, pow_zero, mul_one, one_mul]
  · intro z hz v
    have hc := curvature_cs (fun k => f k z) (fun i k => B i (f k) z) v (hpos z hz)
    simp only [LB_logsum hf _ _ z hz (hpos z hz)]
    exact hc

theorem ValidLog.mix {n m t : ℕ} {u v : X → ℝ} {a : ℝ} (h : ValidLog n u) (g : ValidLog m v)
    (ha : 0 ≤ a) (ht : a*n + m = (t:ℝ)) : ValidLog t (fun z => a*u z + v z) := by
  constructor
  · intro z hz
    exact (contDiffAt_const.mul (h.smooth z hz)).add (g.smooth z hz)
  · intro b c hb hc z hz
    have h₁ := h.equiv b c hb hc z hz
    have h₂ := g.equiv b c hb hc z hz
    simp only [cplx, pow_zero, mul_one, one_mul, Complex.ofReal_inj] at h₁ h₂
    simp only [cplx, h₁, h₂, pow_zero, mul_one, one_mul]
  · exact h.curved.mix g.curved h.smooth g.smooth ha ht

end Lee.Phase.Wt

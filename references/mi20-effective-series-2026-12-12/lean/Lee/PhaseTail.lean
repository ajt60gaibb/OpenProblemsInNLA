import Lee.PhaseTailRange
import Lee.PhaseAngle

/-! Spectral comparison at unit directions of the pencil. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Lee.Cert Matrix Real
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem phaseTail {H N : ℕ} (hH : 4 ≤ H) (hN : 0 < N)
    {M : Mat N} {U : Mat (deg H)} (hm : M.IsHermitian) (hu : U.IsHermitian)
    (hm' : ‖M‖ ≤ 2) (hu' : ‖U‖ ≤ 4)
    (h : ∀ θ ∈ Set.Icc (0:ℝ) π, |tail U (4*Real.cos θ) - wave H hm θ / π| ≤ 1) :
    ∀ t : ℝ, tail M (t+1/H) / N ≤ tail U t / deg H + 2*(1/H) ∧
      tail U (t+1/H) / deg H ≤ tail M t / N + 2*(1/H) := by
  have hh : 0 < H := by omega
  have hd : 0 < deg H := by unfold deg k; positivity
  refine cosine_tail hd hN hm hu (hm'.trans (by norm_num)) hu' (by positivity) ?_
  intro θ hθ
  have bound (i : Fin N) : |hm.eigenvalues i| ≤ 2 := by
    let : Nonempty (Fin N) := ⟨i⟩
    have hu := spectrum.norm_le_norm_of_mem (hm.eigenvalues_mem_spectrum_real i)
    rw [Real.norm_eq_abs] at hu
    exact hu.trans hm'
  have hb (i : Fin N) := (phaseAngle hH (bound i)).2.2.2 θ hθ
  exact phase_for_threshold hH hN hm hθ
    (fun i => ⟨(hb i).1, (hb i).2.1⟩) (fun i => (hb i).2.2) (h θ hθ)

end Lee.Phase

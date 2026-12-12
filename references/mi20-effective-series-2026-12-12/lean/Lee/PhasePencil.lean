import Lee.PhaseDirection
import Lee.PhaseWave
import Lee.PhasePoly
import Lee.PhaseScale
import Lee.PhaseRealize
import Lee.PhaseTail

/-!
The pencil estimate from alternating signs of a torus approximation and a
Hermitian realization theorem. One bivariate polynomial is used in all
directions. Its roots are recovered using the phase in each direction,
including the opposite orientation of each line.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Phase
open Real Lee.Cert
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem degree_eq (H : ℕ) : deg H = 10^8 * H^5 := by
  unfold deg k
  ring

theorem pencil (hT : TorusSigns) (hV : HermitianRepresentation) : PencilTheorem := by
  intro H hH N hN A B ha hb ha' hb'
  have hH' : 0 < H := by omega
  have hn : 0 < deg H := by rw [degree_eq]; positivity
  obtain ⟨G,hg,hsgn⟩ := hT H hH N hN A B ha hb ha' hb'
  obtain ⟨P,hd,hl,hP⟩ := polynomial hg
  have htrack : Tracks P G := hP
  have hw (a b : ℝ) (hab : a^2+b^2=1) :=
    wave_properties hH hN (herm ha hb a b) (contraction_line ha' hb' hab)
  have hc (a b : ℝ) (hab : a^2+b^2=1) :=
    phaseCount hn (circle_continuous G a b).continuousOn
      (hw a b hab).1 (hw a b hab).2.1 (hw a b hab).2.2.1 (hw a b hab).2.2.2 (hsgn a b hab)
  have h01 : (0:ℝ)^2+1^2=1 := by norm_num
  have hg0 : 0 < circle G 0 1 0 := by
    have hh := hsgn 0 1 h01 0 ⟨le_rfl,Real.pi_pos.le⟩ 0 (Nat.zero_le _)
      (by rw [(hw 0 1 h01).2.1]; simp)
    simpa using hh
  have hroots := affine_roots htrack (fun a b hab => by
    obtain ⟨w,hi,hz,_⟩ := hc a b hab
    exact ⟨w,hi,hz⟩)
  obtain ⟨C,D,hC,hD,hrep⟩ := normalize hV hn hd hl (tracks_nonzero htrack hg0) hroots
  refine ⟨deg H,C,D,hn,(degree_eq H).le,hC,hD,?_⟩
  apply allDirections hN hn ha hb hC hD (by positivity)
  intro a b hab hb0
  obtain ⟨w,hi,hz,hcnt⟩ := hc a b hab
  have he : b⁻¹*b=1 := inv_mul_cancel₀ hb0
  have hr (i : Fin (deg H)) :
      ((b⁻¹*a) • C + D).charpoly.eval ((4*b⁻¹*Real.cos (w i) : ℝ) : ℂ) = 0 := by
    apply hrep
    rw [htrack _ a b b⁻¹ _ hab rfl he, (hz i).2, mul_zero, Complex.ofReal_zero]
  obtain ⟨hU,hcount⟩ := realize hC hD rfl he hi (fun i => (hz i).1) hr
  refine ⟨hU, phaseTail hH hN (herm ha hb _ _) (herm hC hD _ _)
    (contraction_line ha' hb' hab) hU ?_⟩
  intro θ hθ
  rw [hcount θ hθ]
  exact hcnt θ hθ

end Lee.Phase

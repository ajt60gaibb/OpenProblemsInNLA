import Lee.WpCurv
import Lee.WtComm
import Lee.WtMon

/-! The explicit regularized weight used in bidisk approximation. Its
two logarithmic terms have degrees N and k. Scaling the first curvature
matrix by (deg − k)/N gives the prescribed total circle weight. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open scoped ContDiff ComplexConjugate

theorem good_of_holomorphic {n : ℕ} {f : F}
    (hs : ContDiff ℝ ∞ f) (hf : Differentiable ℂ f) (he : Equiv n f) : Good n f := by
  refine ⟨hs, fun i => wp_contDiff_B i hs, holo_L_zero hf, ?_⟩
  intro i j z hz
  have h : Smooth f := fun _ _ => hs.contDiffAt
  have hl : L j f = 0 := funext (holo_L_zero hf j)
  rw [L_B i j h he hz, hl]
  have hb : B i 0 z = 0 := by simp [B,L]
  rw [hb, zero_sub, neg_mul]

private theorem bundle_equiv {n : ℕ} (G : Coeff n) (η : ℝ)
    (u : Option (Bool × Bool)) : Equiv n (bundle G η u) := by
  cases u with
  | none => exact equiv_homog G
  | some p =>
    intro a b ha hb z hz
    simp only [bundle, corner_equiv n p a b ha hb z hz]
    ring

private theorem bundle_good {n : ℕ} (G : Coeff n) (η : ℝ)
    (u : Option (Bool × Bool)) : Good n (bundle G η u) := by
  refine good_of_holomorphic ?_ ?_ (bundle_equiv G η u)
  · cases u with
    | none => exact wp_homog_smooth G
    | some p => exact contDiff_const.mul (corner_smooth n p)
  · cases u with
    | none => exact wp_homog_holo G
    | some p => exact differentiable_const _ |>.mul (corner_holo n p)

theorem mass_valid {n : ℕ} (G : Coeff n) {η : ℝ} (hη : 0 < η) :
    ValidLog n (fun z => Real.log (mass G η z)) := by
  rw [mass_eq G hη.le]
  apply logsum_valid _ (bundle_good G η) (bundle_equiv G η)
  intro z hz
  rw [← mass_eq G hη.le]
  exact mass_pos G hη hz

theorem edges_valid (n : ℕ) : ValidLog n (fun z => Real.log (edges n z)) := by
  rw [edges_eq]
  refine logsum_valid _ (fun u => good_of_holomorphic (corner_smooth n u)
    (corner_holo n u) (corner_equiv n u)) (corner_equiv n) ?_
  intro z hz
  rw [← edges_eq n]
  exact edges_pos n hz

theorem weight_valid {H N : ℕ} (hH : 4 ≤ H) (hN : 0 < N) (G : Coeff N) {η : ℝ} (hη : 0 < η) :
    (∀ z ∈ U, ContDiffAt ℝ ∞ (weight H G η) z) ∧ Equiv 0 (cplx (weight H G η)) ∧
      Curved (deg H) (weight H G η) := by
  have hk : k H ≤ deg H := Nat.le_mul_of_pos_left _ (by omega)
  have he : (((deg H - k H : ℕ) : ℝ) / N) * N + k H = (deg H : ℝ) := by
    rw [div_mul_cancel₀ _ (by positivity), Nat.cast_sub hk, sub_add_cancel]
  have hv : ValidLog (deg H) (weight H G η) :=
    (mass_valid G hη).mix (edges_valid (k H)) (by positivity) he
  exact ⟨hv.smooth,hv.equiv,hv.curved⟩

end Lee.Phase.Wt

import Lee.PhaseAngle

/-! Continuity, endpoint values and monotonicity of the phase of a matrix pencil. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Real Matrix Set
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem wave_properties {H N : ℕ} (hH : 4 ≤ H) (hN : 0 < N)
    {M : Mat N} (hm : M.IsHermitian) (hm' : ‖M‖ ≤ 2) :
    ContinuousOn (wave H hm) (Icc 0 π) ∧ wave H hm 0 = 0 ∧
      wave H hm π = (deg H:ℝ)*π ∧ MonotoneOn (wave H hm) (Icc 0 π) := by
  have hx (i : Fin N) : |hm.eigenvalues i| ≤ 2 := by
    let : Nonempty (Fin N) := ⟨i⟩
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem (hm.eigenvalues_mem_spectrum_real i)).trans hm'
  have hb (i : Fin N) := phaseAngle hH (hx i)
  refine ⟨?_,?_,?_,?_⟩
  · have hs : ContinuousOn (fun θ => ∑ i, beta H (hm.eigenvalues i) θ) (Icc 0 π) :=
      continuousOn_finsetSum _ (fun i _ => (hb i).1)
    exact (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hs)
  · have he (i : Fin N) := (hb i).2.1
    simp [wave,he]
  · have he (i : Fin N) := (hb i).2.2.1
    have hk : k H ≤ deg H := Nat.le_mul_of_pos_left _ (by omega : 0 < H)
    have hN' : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    simp only [wave, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hN', Nat.cast_sub hk]
    ring
  · intro θ hθ φ hφ hθφ
    exact add_le_add (mul_le_mul_of_nonneg_left hθφ (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => beta_mono hH (hx i) hθ hφ hθφ))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem circle_continuous {n : ℕ} (G : Coeff n) (a b : ℝ) :
    Continuous (circle G a b) := by
  have hq : Continuous q := by unfold q; fun_prop
  have hqn : ∀ t, q t ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hx : Continuous (fun t => ((a:ℂ)+b*Complex.I) / q t) :=
    continuous_const.div hq hqn
  have hy : Continuous (fun t => ((a:ℂ)-b*Complex.I) / q t) :=
    continuous_const.div hq hqn
  unfold circle torus
  exact Complex.continuous_re.comp ((hq.pow n).mul
    (continuous_finsetSum _ (fun c _ => continuous_finsetSum _ (fun d _ =>
      (continuous_const.mul (hx.pow c.val)).mul (hy.pow d.val)))))

end Lee.Phase

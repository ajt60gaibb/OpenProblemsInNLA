import Lee.PhaseDef
import Lee.PhaseTailBase

/-! Averaging the scalar argument bound over the spectrum, including
eigenvalues at a threshold. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Lee.Block Lee.Cert Matrix Real
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {N H : ℕ} {X : Mat N} {θ : ℝ}

/-- The interval of uncertainty around the threshold is charged only
horizontally. Each eigenvalue contributes at most one to either count. -/
private theorem bracket_one {x z u ε s : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u ∧ u ≤ 1)
    (h : s ≤ |z-x| → |u - (if z < x then 1 else 0)| ≤ ε) (hs : 0 < s) :
    (if z+s < x then (1:ℝ) else 0) ≤ u+ε ∧
    u ≤ (if z-s < x then (1:ℝ) else 0)+ε := by
  constructor
  · split
    · rename_i h₁
      have h₂ := (abs_le.mp (h ((show s ≤ -(z-x) by linarith).trans (neg_le_abs _)))).1
      rw [ite_eq_left (by linarith : z < x)] at h₂
      linarith
    · exact add_nonneg hu.1 hε
  · split
    · exact hu.2.trans (le_add_of_nonneg_right hε)
    · rename_i h₁
      have h₂ := (abs_le.mp (h ((show s ≤ z-x by linarith).trans (le_abs_self _)))).2
      rw [ite_eq_right (by linarith : ¬z < x)] at h₂
      linarith

private theorem average_shift {f g : Fin N → ℝ} {e : ℝ} (hN : 0 < N)
    (h : ∀ i, f i ≤ g i + e) :
    (∑ i, f i) / N ≤ (∑ i, g i) / N + e := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hh
  exact (div_le_div_of_nonneg_right hh hn.le).trans_eq (by
    rw [add_div, mul_div_cancel_left₀ _ hn.ne'])

theorem phase_for_threshold (hH : 4 ≤ H) (hN : 0 < N)
    (hx : X.IsHermitian) (hθ : θ ∈ Set.Icc (0:ℝ) π)
    (hb : ∀ i, beta H (hx.eigenvalues i) θ ∈ Set.Icc (0:ℝ) π)
    (hβ : ∀ i, 1/(H:ℝ) ≤ |4*cos θ - hx.eigenvalues i| →
      |beta H (hx.eigenvalues i) θ / π - (if 4*cos θ < hx.eigenvalues i then 1 else 0)|
        ≤ 1/(8*(H:ℝ)))
    {y : ℝ} (hy : |y - wave H hx θ / π| ≤ 1) :
    tail X (4*cos θ + 1/(H:ℝ)) / N ≤ y / deg H + 2*(1/(H:ℝ)) ∧
    y / deg H ≤ tail X (4*cos θ - 1/(H:ℝ)) / N + 2*(1/(H:ℝ)) := by
  let f := fun i => beta H (hx.eigenvalues i) θ / π
  let B := (∑ i, f i) / (N:ℝ)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hH' : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hk : (2:ℝ) ≤ k H := by
    have hc : 2 ≤ 100 * H := by omega
    exact_mod_cast (show 2 ≤ (100*H)^4 from hc.trans
      (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) (100*H)))
  have hd : (deg H:ℝ) = H * (k H:ℝ) := by simp [deg]
  have hkd : k H ≤ deg H := Nat.le_mul_of_pos_left _ (by omega)
  have he (i : Fin N) : 0 ≤ f i ∧ f i ≤ 1 :=
    ⟨div_nonneg (hb i).1 pi_pos.le, (div_le_one pi_pos).mpr (hb i).2⟩
  have hB : 0 ≤ B ∧ B ≤ 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (he i).1) hn.le, (div_le_one hn).mpr ?_⟩
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (he i).2)).trans_eq (by simp)
  have hθ' : 0 ≤ θ / π ∧ θ / π ≤ 1 :=
    ⟨div_nonneg hθ.1 pi_pos.le, (div_le_one pi_pos).mpr hθ.2⟩
  have hw : wave H hx θ / π = (k H:ℝ)*(θ/π) + ((deg H:ℝ)-k H)*B := by
    unfold B f wave
    rw [Nat.cast_sub hkd, ← Finset.sum_div]
    ring
  rw [hw] at hy
  have herr := phase_average_error hk hH' hd hθ' hB hy
  have hcomp (i : Fin N) := bracket_one (by positivity : 0 ≤ 1/(8*(H:ℝ)))
    (he i) (hβ i) (by positivity)
  have hl := average_shift hN (fun i => (hcomp i).1)
  have hr := average_shift hN (fun i => (hcomp i).2)
  rw [tail, tail, spectralSum_eq _ hx, spectralSum_eq _ hx]
  constructor
  · exact hl.trans (show B + 1/(8*(H:ℝ)) ≤ _ by
      linarith only [herr,neg_le_abs (y / (deg H:ℝ) - B)])
  · exact le_trans (show _ ≤ B + (2*(1/(H:ℝ)) - 1/(8*(H:ℝ))) by
      linarith only [herr,le_abs_self (y / (deg H:ℝ) - B)]) (by
      unfold B; linarith only [hr])

end Lee.Phase

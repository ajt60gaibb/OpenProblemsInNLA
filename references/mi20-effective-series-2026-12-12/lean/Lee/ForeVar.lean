import Lee.ForeBase
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
Variation of the penalized objective along the product-preserving orbit.
The right tangent at the displaced positive matrix gives a one-sided estimate
for the difference quotient even at a singular minimizer.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Fore
open Lee.Block Matrix NLA.MI20 Filter
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology NNReal

variable {n : ℕ} {p a t : ℝ} {Q X Y : Mat n}

private theorem pow_shift (hp : 1 < p) (hy : Y.PosSemidef) :
    Y ^ (p-1) * Y = Y ^ p := by
  let r : ℝ≥0 := ⟨p-1,sub_nonneg.mpr hp.le⟩
  have hr : 0 < r := sub_pos.mpr hp
  have he := CFC.nnrpow_add (a := Y) hr (show (0:ℝ≥0) < 1 by norm_num)
  rw [CFC.nnrpow_eq_rpow (by positivity), CFC.nnrpow_eq_rpow hr, CFC.nnrpow_one Y hy.nonneg,
    NNReal.coe_add, NNReal.coe_one, show (r:ℝ) = p-1 from rfl, sub_add_cancel] at he
  exact he.symm

private theorem orb_charpoly (G : Mat n) (hg : IsUnit G.det) (X Y : Mat n) :
    ((G⁻¹ * X * (G⁻¹)ᴴ) * (Gᴴ * Y * G)).charpoly = (X*Y).charpoly := by
  have hi : (G⁻¹)ᴴ * Gᴴ = 1 := by rw [← conjTranspose_mul, mul_nonsing_inv G hg, conjTranspose_one]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (G⁻¹ * X), hi, mul_one, charpoly_mul_comm,
    ← mul_assoc, ← mul_assoc, mul_nonsing_inv G hg, one_mul]

private def affine (J : Mat n) (t : ℝ) : Mat n := 1 + t • J

private theorem inv_expansion (J : Mat n) (hg : IsUnit (affine J t).det) :
    (affine J t)⁻¹ = 1 + t • (-(J * (affine J t)⁻¹)) := by
  have h := mul_nonsing_inv (affine J t) hg
  rw [show affine J t * (affine J t)⁻¹ = (1 + t • J) * (affine J t)⁻¹ from rfl,
    add_mul, one_mul, Matrix.smul_mul] at h
  rw [smul_neg, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq h

private theorem orb_X (X G L : Mat n) (h : G = 1 + t • L) :
    G * X * Gᴴ = X + t • (L * X * Gᴴ + X * Lᴴ) := by
  calc
    _ = (1 + t • L) * X * Gᴴ := by rw [← h]
    _ = X * Gᴴ + t • (L * X * Gᴴ) := by
      rw [add_mul, one_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul]
    _ = _ := by
      rw [show X * Gᴴ = X + t • (X * Lᴴ) by
        rw [h, conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one,
          mul_add, mul_one, Matrix.mul_smul], smul_add, add_assoc,
        add_comm (t • (X * Lᴴ))]

private theorem orb_Y (Y G J : Mat n) (h : G = 1 + t • J) :
    Gᴴ * Y * G = Y + t • (Jᴴ * Y * G + Y * J) := by
  simpa only [conjTranspose_conjTranspose] using
    (orb_X (t := t) Y Gᴴ Jᴴ (by rw [h, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, star_trivial]))

private theorem penalty_step (W E : Mat n) (t : ℝ) :
    (trace ((W + t • E)ᴴ * (W + t • E))).re =
      (trace (Wᴴ * W)).re +
        t * (trace (Eᴴ * (W + t • E) + Wᴴ * E)).re := by
  rw [conjTranspose_add, conjTranspose_smul, star_trivial, add_mul, Matrix.smul_mul,
    mul_add Wᴴ, Matrix.mul_smul, add_assoc, ← smul_add, add_comm (Wᴴ * E),
    trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

private theorem slope_nonneg (hp : 1 < p) (hy : Y.PosSemidef)
    (ho : Optimal p a Q X Y) (ht : 0 < t) (U V : Mat n)
    (hx' : (X+t • U).PosSemidef) (hy' : (Y+t • V).PosSemidef)
    (he : ((X+t • U)*(Y+t • V)).charpoly = (X*Y).charpoly) :
    0 ≤ p * (trace (((Y+t • V) ^ (p-1)) * V)).re +
      a * (trace ((U-V)ᴴ * ((X-Y-Q) + t • (U-V)) + (X-Y-Q)ᴴ * (U-V))).re := by
  have h := ho _ _ hx' hy' he
  unfold cost at h
  rw [show X + t • U - (Y+t • V) - Q = X-Y-Q + t • (U-V) by rw [smul_sub]; abel,
    penalty_step] at h
  have h' := Taper.tangent hp hy' hy
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, Matrix.mul_neg, Matrix.mul_smul,
    trace_neg, trace_smul, Complex.neg_re, Complex.smul_re, smul_eq_mul] at h'
  apply nonneg_of_mul_nonneg_right _ ht
  linarith only [h, h']

private theorem affine_inv_continuous (J : Mat n) :
    ContinuousAt (fun t => (affine J t)⁻¹) 0 := by
  have hc : Continuous (affine J) := by unfold affine; fun_prop
  have hh : ContinuousAt (Inv.inv : Mat n → Mat n) (affine J 0) := by
    refine continuousAt_matrix_inv _ ?_
    have h₀ : (affine J 0).det ≠ 0 := by simp [affine]
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h₀
  exact hh.comp hc.continuousAt

private theorem gradient_continuous (hp : 1 < p) (hy : Y.PosSemidef) (J : Mat n) :
    Continuous (fun t => ((affine J t)ᴴ * Y * affine J t) ^ (p-1)) := by
  have hc : Continuous (affine J) := by unfold affine; fun_prop
  have he (t : ℝ) := hy.conjTranspose_mul_mul_same (affine J t)
  simp_rw [fun t => CFC.rpow_eq_cfc_real (y := p-1) (he t).nonneg]
  exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) _ (by simp) (by fun_prop)
    (fun t => (he t).isHermitian.isSelfAdjoint)
    (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le))).continuousOn

private theorem re_trace_cont {f : ℝ → Mat n} (hc : ContinuousAt f 0) :
    ContinuousAt (fun t => (trace (f t)).re) 0 :=
  (show Continuous (fun A : Mat n => (trace A).re) by fun_prop).continuousAt.comp hc

private theorem first_variation (hp : 1 < p) (hx : X.PosSemidef)
    (hy : Y.PosSemidef) (ho : Optimal p a Q X Y) (J : Mat n) :
    0 ≤ p * (trace ((Y ^ (p-1)) * (Jᴴ * Y + Y * J))).re +
      a * (trace (((-J * X + X * (-J)ᴴ) - (Jᴴ * Y + Y * J))ᴴ * (X-Y-Q) +
        (X-Y-Q)ᴴ * ((-J * X + X * (-J)ᴴ) - (Jᴴ * Y + Y * J)))).re := by
  let G := affine J
  let L := fun t => -(J * (G t)⁻¹)
  let U := fun t => L t * X * ((G t)⁻¹)ᴴ + X * (L t)ᴴ
  let V := fun t => Jᴴ * Y * G t + Y * J
  let W := X-Y-Q
  let H := fun t => (G t)ᴴ * Y * G t
  let f := fun t : ℝ => p * (trace ((H t ^ (p-1)) * V t)).re +
      a * (trace ((U t - V t)ᴴ * (W + t • (U t - V t)) + Wᴴ * (U t - V t))).re
  have hc : Continuous G := by unfold G affine; fun_prop
  have hi : ContinuousAt (fun t => (G t)⁻¹) 0 := affine_inv_continuous J
  have hl : ContinuousAt L 0 := (continuousAt_const.mul hi).neg
  have hu : ContinuousAt U 0 :=
    ((hl.mul continuousAt_const).mul hi.star).add (continuousAt_const.mul hl.star)
  have hv : Continuous V := by unfold V; fun_prop
  have hH : Continuous (fun t => H t ^ (p-1)) := gradient_continuous hp hy J
  have hf : ContinuousAt f 0 := by
    have hu' := hu.sub hv.continuousAt
    refine (continuousAt_const.mul (re_trace_cont (hH.mul hv).continuousAt)).add
      (continuousAt_const.mul (re_trace_cont ?_))
    exact (hu'.star.mul (continuousAt_const.add (continuousAt_id.smul hu'))).add
      (continuousAt_const.mul hu')
  have hf' : 0 ≤ f 0 := by
    apply ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0 :=
      hc.matrix_det.continuousAt.eventually_ne (by simp [G, affine])
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with t hn' ht
    have hg : IsUnit (G t).det := isUnit_iff_ne_zero.mpr hn'
    have h₁ : (G t)⁻¹ * X * ((G t)⁻¹)ᴴ = X + t • U t :=
      orb_X _ _ _ (inv_expansion J hg)
    have h₂ : (G t)ᴴ * Y * G t = Y + t • V t := orb_Y _ _ _ rfl
    dsimp only [f, H]
    rw [h₂]
    exact slope_nonneg hp hy ho ht (U t) (V t)
      (by rw [← h₁]; exact hx.mul_mul_conjTranspose_same _)
      (by rw [← h₂]; exact hy.conjTranspose_mul_mul_same _)
      (by rw [← h₁, ← h₂]; exact orb_charpoly _ hg _ _)
  simpa only [f, H, W, U, V, L, G, affine, zero_smul, add_zero, one_mul, mul_one,
    conjTranspose_one, inv_one] using hf'

private theorem trace_real_star (J : Mat n) : (trace Jᴴ).re = (trace J).re := by
  rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]

private theorem trace_V {Z : Mat n} (hz : Z.IsHermitian) (hy : Y.IsHermitian) (J : Mat n) :
    (trace (Z * (Jᴴ * Y + Y * J))).re = 2 * (trace (Z * Y * J)).re := by
  rw [mul_add, trace_add, Complex.add_re, ← trace_real_star (Z * (Jᴴ * Y)),
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hy.eq, hz.eq,
    trace_mul_comm (Y * J), ← mul_assoc, two_mul]

private theorem trace_U {Z : Mat n} (hz : Z.IsHermitian) (hx : X.IsHermitian) (J : Mat n) :
    (trace (Z * (J * X + X * Jᴴ))).re = 2 * (trace (X * Z * J)).re := by
  rw [mul_add, trace_add, Complex.add_re, ← trace_real_star (Z * (X * Jᴴ)),
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hx.eq, hz.eq,
    ← mul_assoc, trace_mul_cycle Z J X, trace_mul_comm (J * X) Z,
    ← mul_assoc, trace_mul_cycle Z J X, two_mul]

private theorem trace_penalty {W : Mat n} (hw : W.IsHermitian) (hx : X.IsHermitian)
    (hy : Y.IsHermitian) (J : Mat n) :
    (trace (((-J * X + X * (-J)ᴴ) - (Jᴴ * Y + Y * J))ᴴ * W +
        Wᴴ * ((-J * X + X * (-J)ᴴ) - (Jᴴ * Y + Y * J)))).re =
      -4 * ((trace (X * W * J)).re + (trace (W * Y * J)).re) := by
  let E := (-J * X + X * (-J)ᴴ) - (Jᴴ * Y + Y * J)
  have he : E = -(J * X + X * Jᴴ) - (Jᴴ * Y + Y * J) := by
    unfold E
    rw [conjTranspose_neg, neg_mul, mul_neg, ← neg_add]
  change (trace (Eᴴ * W + Wᴴ * E)).re = _
  rw [trace_add, Complex.add_re, ← trace_real_star (Eᴴ * W), conjTranspose_mul,
    conjTranspose_conjTranspose, hw.eq, he, mul_sub, mul_neg, trace_sub, trace_neg,
    Complex.sub_re, Complex.neg_re, trace_U hw hx, trace_V hw hy]
  ring

private theorem directional {D : Mat n} (hp : 1 < p) (hq : Q.IsHermitian)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (ho : Optimal p a Q X Y)
    (hd : D = (2*a/p) • (X-Y-Q)) (J : Mat n) :
    (trace ((X * D + D * Y - Y ^ p) * J)).re ≤ 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := first_variation hp hx hy ho J
  have hw := (hx.isHermitian.sub hy.isHermitian).sub hq
  have hz : (Y ^ (p-1)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  rw [trace_penalty hw hx.isHermitian hy.isHermitian, trace_V hz hy.isHermitian,
    pow_shift hp hy] at h
  rw [hd, sub_mul, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, trace_sub, trace_add, trace_smul, trace_smul, Complex.sub_re,
    Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  field_simp
  linarith only [h]

/-- At the penalized minimum the Sylvester multiplier equation holds.
This proof does not require invertibility of either input. -/
theorem stationarity (hp : 1 < p) (_ha : 0 < a) (hq : Q.IsHermitian)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (ho : Optimal p a Q X Y) :
    ∃ D : Mat n, D.IsHermitian ∧ X * D + D * Y = Y ^ p := by
  let D := (2*a/p) • (X-Y-Q)
  have hd : D.IsHermitian := ((hx.isHermitian.sub hy.isHermitian).sub hq).smul (star_trivial _)
  let A := X * D + D * Y - Y ^ p
  have h : (trace (A * Aᴴ)).re ≤ 0 := directional hp hq hx hy ho rfl Aᴴ
  have h' := Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose A).trace_nonneg
  have h₀ : A = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    (Complex.ext (le_antisymm h h'.1) h'.2.symm)
  exact ⟨D,hd,sub_eq_zero.mp h₀⟩

end Lee.Fore

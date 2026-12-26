import Lee.BandALTMatrix

/-! Araki–Lieb–Thirring for positive matrices, by scalar three-lines interpolation.
The convention for complex powers at zero keeps the trace holomorphic even if
the positive matrices have nontrivial kernels. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open NLA.MI20 NLA.MI20.Internal Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ALT

variable {n : ℕ} {W D C : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}

def g (s : ℝ) (z : ℂ) := (s:ℂ) * z
def j (s : ℝ) (z : ℂ) := ((s/2:ℝ):ℂ) * z
def q (s : ℝ) (z : ℂ) := (s:ℂ) - j s z

theorem g_re (s : ℝ) (z : ℂ) : (g s z).re = s*z.re := by simp [g]
theorem j_re (s : ℝ) (z : ℂ) : (j s z).re = (s/2)*z.re := by simp [j]
theorem q_re (s : ℝ) (z : ℂ) : (q s z).re = s - (s/2)*z.re := by simp [q, j_re]

def phi (s : ℝ) (hc : C.PosSemidef) (hd : D.PosSemidef) (hw : W.PosSemidef)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (z : ℂ) : ℂ :=
  Matrix.trace (Z hc (q s z) * (star U : Matrix.unitaryGroup (Fin n) ℂ).val *
    (Z hd (j s z) * Z hw (g s z)))

theorem good_phi (hs : 0 < s) (hc : C.PosSemidef) (hd : D.PosSemidef) (hw : W.PosSemidef)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : Good (phi s hc hd hw U) := by
  have hh (z : ℂ) (hz : z ∈ strip) : 0 ≤ s*z.re ∧ s*z.re ≤ s :=
    ⟨mul_nonneg hs.le hz.1, mul_le_of_le_one_right hs.le hz.2⟩
  have hg : GoodMat (fun z => Z hw (g s z)) :=
    GoodMat.zpow hw (by unfold g; fun_prop) (L:=0) (H:=s)
      (by intro z hz; rw [g_re]; exact hh z hz)
  have hj : GoodMat (fun z => Z hd (j s z)) :=
    GoodMat.zpow hd (by unfold j; fun_prop) (L:=0) (H:=s)
      (by intro z hz; rw [j_re]; constructor <;> linarith [(hh z hz).1,(hh z hz).2])
  have hq : GoodMat (fun z => Z hc (q s z)) :=
    GoodMat.zpow hc (by unfold q j; fun_prop) (L:=0) (H:=s)
      (by intro z hz; rw [q_re]; constructor <;> linarith [(hh z hz).1,(hh z hz).2])
  exact ((hq.mul (GoodMat.const _)).mul (hj.mul hg)).trace

theorem hs_z (hc : C.PosSemidef) {b : ℂ} (hb : b.re = s/2) (hs : 0 < s) :
    (schattenNorm 2 (Z hc b))^2 = (Matrix.trace (C ^ s)).re := by
  rw [Internal.schattenNorm_two_sq, Z_normal,
    Z_star hc (by rw [hb]; positivity), hb, add_halves]

theorem bound_zero (hs : 0 < s) (hc : C.PosSemidef) (hd : D.PosSemidef)
    (hw : W.PosSemidef) (U : Matrix.unitaryGroup (Fin n) ℂ) (z : ℂ) (hz : z.re = 0) :
    ‖phi s hc hd hw U z‖ ≤ (Matrix.trace (C ^ s)).re := by
  let b := ((1/2:ℝ):ℂ) * q s z
  have hb : b.re = s/2 := by simp [b, q_re, hz]; ring
  have hb' : q s z = b + b := by unfold b; push_cast; ring
  let T := Z hc b
  let X := T * (star U : Matrix.unitaryGroup (Fin n) ℂ).val * Z hd (j s z)
  let Y := Z hw (g s z) * T
  have hf : phi s hc hd hw U z = Matrix.trace (X * Y) := by
    unfold phi X Y T
    rw [hb', ← Z_add]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (Z hc b)]
    simp only [Matrix.mul_assoc]
  have hx : (schattenNorm 2 X)^2 ≤ (Matrix.trace (C ^ s)).re := by
    unfold X
    refine (hs_contract _ _ (Z_contract hd (by rw [j_re,hz,mul_zero]))).trans_eq ?_
    rw [schattenNorm_mul_unitary]
    exact hs_z hc hb hs
  have hy : (schattenNorm 2 Y)^2 ≤ (Matrix.trace (C ^ s)).re := by
    rw [← schattenNorm_two_conjTranspose, show Y = _ from rfl, Matrix.conjTranspose_mul]
    have hw' := Z_contract hw (z:=g s z) (by rw [g_re,hz,mul_zero])
    refine (hs_contract _ _ ?_).trans_eq ?_
    · rw [Matrix.conjTranspose_conjTranspose, Z_normal]
      exact hw'
    · rw [schattenNorm_two_conjTranspose]
      exact hs_z hc hb hs
  rw [hf]
  exact (norm_trace_bound X Y).trans (by linarith)

theorem bound_one (hs : 0 < s) (hc : C.PosSemidef) (hd : D.PosSemidef)
    (hw : W.PosSemidef) (U : Matrix.unitaryGroup (Fin n) ℂ) (z : ℂ) (hz : z.re = 1) :
    ‖phi s hc hd hw U z‖ ≤
      ((Matrix.trace (C ^ s)).re + (Matrix.trace (W ^ (2*s) * D ^ s)).re)/2 := by
  unfold phi
  refine (norm_trace_bound _ _).trans_eq ?_
  have hq : (q s z).re = s/2 := by rw [q_re,hz]; ring
  have hg : (g s z).re = s := by rw [g_re,hz,mul_one]
  have hj : (j s z).re = s/2 := by rw [j_re,hz,mul_one]
  rw [schattenNorm_mul_unitary, hs_z hc hq hs, Internal.schattenNorm_two_sq,
      Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Z hd _)ᴴ (Z hd _) (Z hw _),
      Z_normal hd, Z_star hd (by rw [hj]; positivity), hj, add_halves,
      Matrix.trace_mul_cycle', ← Matrix.mul_assoc, Z_star hw (by rw [hg]; positivity),
      hg, two_mul]

theorem polar (hd : D.PosSemidef) (hw : W.PosSemidef) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      D ^ (1/2:ℝ) * W = U.val * ((W * D * W) ^ (1/2:ℝ)) := by
  let A := D ^ (1/2:ℝ) * W
  obtain ⟨U,hu⟩ := Internal.exists_unitary_mul_matrixAbs A
  refine ⟨U, hu.trans ?_⟩
  have hc : (W * D * W).PosSemidef := by
    simpa only [hw.isHermitian.eq] using hd.conjTranspose_mul_mul_same W
  have hd' : (D ^ (1/2:ℝ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hh : Aᴴ * A = W * D * W := by
    unfold A
    rw [Matrix.conjTranspose_mul, hw.isHermitian.eq, hd'.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (D ^ (1/2:ℝ)),
      ALT.pow_add hd (by norm_num) (by norm_num), add_halves, CFC.rpow_one _ hd.nonneg,
      Matrix.mul_assoc]
  congr 1
  apply Internal.posSemidef_eq_of_sq_eq (Internal.matrixAbs_posSemidef _)
    (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg)
  rw [Internal.matrixAbs_mul_self, hh, ALT.pow_add hc (by norm_num) (by norm_num),
    add_halves, CFC.rpow_one _ hc.nonneg]

theorem phi_mid (hs : 1 < s) (hc : C.PosSemidef) (hd : D.PosSemidef)
    (hw : W.PosSemidef) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hu : D ^ (1/2:ℝ) * W = U.val * C ^ (1/2:ℝ)) :
    phi s hc hd hw U ((s⁻¹:ℝ):ℂ) = Matrix.trace (C ^ s) := by
  have hs0 : 0 < (s:ℂ).re := by simp; linarith
  have hsn : (s:ℂ) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs0
    exact lt_irrefl _ hs0
  have hg : g s ((s⁻¹:ℝ):ℂ) = ((1:ℝ):ℂ) := by
    unfold g
    push_cast
    field_simp
  have hj : j s ((s⁻¹:ℝ):ℂ) = ((1/2:ℝ):ℂ) := by
    unfold j
    push_cast
    field_simp
  have hq : q s ((s⁻¹:ℝ):ℂ) = ((s-1/2:ℝ):ℂ) := by
    unfold q
    rw [hj, Complex.ofReal_sub]
  have hU : (star U : Matrix.unitaryGroup (Fin n) ℂ).val * U.val = 1 :=
    Unitary.coe_star_mul_self U
  unfold phi
  rw [hq, hj, hg, Z_real hc (by linarith), Z_real hd (by norm_num),
    Z_real hw zero_lt_one, CFC.rpow_one _ hw.nonneg, hu, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ U.val, hU, Matrix.one_mul,
    ALT.pow_add hc (by linarith) (by norm_num), sub_add_cancel]

end ALT

/-- Araki–Lieb–Thirring trace inequality. -/
theorem alt {n : ℕ} {s : ℝ} {W D : Matrix (Fin n) (Fin n) ℂ}
    (hs : 1 < s) (hw : W.PosSemidef) (hd : D.PosSemidef) :
    spectralSum (fun x => x ^ s) (W * D * W) ≤ (Matrix.trace (W ^ (2*s) * D ^ s)).re := by
  have hc : (W * D * W).PosSemidef := by
    simpa only [hw.isHermitian.eq] using hd.conjTranspose_mul_mul_same W
  obtain ⟨U,hu⟩ := ALT.polar hd hw
  have hs0 := zero_lt_one.trans hs
  have he := (ALT.good_phi hs0 hc hd hw U).interp (ALT.bound_zero hs0 hc hd hw U)
    (ALT.bound_one hs0 hc hd hw U) (inv_pos.mpr hs0) (inv_lt_one_of_one_lt₀ hs)
    (by rw [ALT.phi_mid hs hc hd hw U hu]; exact Complex.re_le_norm _)
  rw [← ALT.trace_pow hc]
  linarith

end Lee.Cert

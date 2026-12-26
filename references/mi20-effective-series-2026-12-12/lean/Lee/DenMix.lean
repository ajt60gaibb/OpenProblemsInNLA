import Lee.PieceBasic
import Lee.Supermod

/-!
For a positive matrix, averaging two complementary scalar compressions
cannot increase the corresponding average of the power sums.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Taper
open Matrix Lee.Block NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder
variable {n : ℕ} {p a b : ℝ} {Y P A B : Matrix (Fin n) (Fin n) ℂ}

private theorem spectral_psd (hp : 0 < p) (hy : Y.PosSemidef) :
    spectralSum (fun x => x ^ p) Y = schattenNorm p Y ^ p := by
  have hw := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hw2 := CFC.sqrt_mul_sqrt_self Y hy.nonneg
  simpa only [hw.eq, hw2] using Neutral.row_den hp (CFC.sqrt Y)

private theorem spectral_scale (hp : 0 < p) (hy : Y.PosSemidef) (ha : 0 ≤ a) :
    spectralSum (fun x => x ^ p) (a • Y) = a ^ p * spectralSum (fun x => x ^ p) Y := by
  rw [spectral_psd hp (hy.smul ha), spectral_psd hp hy, schattenNorm_smul_nonneg hp ha,
    Real.mul_rpow ha (Internal.schattenNorm_nonneg _ _)]

private theorem mix_ordered
    (hp : 1 < p) (hp' : p < 2)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : 0 ≤ a) (hab : a ≤ b) :
    spectralSum (fun x => x ^ p) (a • A + b • B) +
      spectralSum (fun x => x ^ p) (b • A + a • B) ≤
    (a^p+b^p)*spectralSum (fun x => x ^ p) (A+B) := by
  have hd := sub_nonneg.mpr hab
  have h := supermod hp hp' ((hA.add hB).smul ha) (hB.smul hd) (hA.smul hd)
  have he : a • (A+B) + (b-a) • B = a • A + b • B := by
    rw [smul_add, add_assoc, ← add_smul, add_sub_cancel]
  have hf : a • (A+B) + (b-a) • A = b • A + a • B := by
    rw [smul_add, add_right_comm, ← add_smul, add_sub_cancel]
  have hg : a • (A+B) + (b-a) • B + (b-a) • A = b • (A+B) := by
    rw [add_assoc, ← smul_add, add_comm B A, ← add_smul, add_sub_cancel]
  have hp0 := zero_lt_one.trans hp
  rw [hg, he, hf, spectral_scale hp0 (hA.add hB) ha, spectral_scale hp0 (hA.add hB) (ha.trans hab),
    ← add_mul] at h
  exact h

theorem den_mix
    (hp : 1 < p) (hp' : p < 2)
    (hy : Y.PosSemidef) (hP : P.IsHermitian) (hP2 : P*P=P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spectralSum (fun x => x ^ p) (piece P a b Y) +
      spectralSum (fun x => x ^ p) (piece P b a Y) ≤
    (a^p+b^p)*spectralSum (fun x => x ^ p) Y := by
  let W := CFC.sqrt Y
  let A := W * P * W
  let B := W * (1-P) * W
  have hw : W * W = Y := CFC.sqrt_mul_sqrt_self Y hy.nonneg
  have hpP : P.PosSemidef := by
    simpa only [hP.eq,hP2] using posSemidef_conjTranspose_mul_self P
  have hpQ : (1-P).PosSemidef := by
    have hh : (1-P).IsHermitian := Matrix.isHermitian_one.sub hP
    have hh2 : (1-P)*(1-P) = 1-P := by
      rw [Matrix.sub_mul, Matrix.mul_sub P, Matrix.mul_one, hP2, sub_self, sub_zero, Matrix.one_mul]
    have ht := posSemidef_conjTranspose_mul_self (1-P)
    rw [hh.eq,hh2] at ht
    exact ht
  have hA : A.PosSemidef := sandwich_psd Y hpP
  have hB : B.PosSemidef := sandwich_psd Y hpQ
  have hs : A+B=Y := by
    unfold A B
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, hw]
  have he (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      spectralSum (fun x => x ^ p) (piece P a b Y) =
      spectralSum (fun x => x ^ p) (a • A + b • B) := by
    have ht : piece P a b Y = (cut P a b * W) * (W * cut P a b) := by
      rw [piece, ← hw, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [ht, Neutral.spectralSum_mul_comm (fun x => x ^ p) (Real.zero_rpow (zero_lt_one.trans hp).ne'),
      ← Matrix.mul_assoc, Matrix.mul_assoc W, cut_sq hP2 ha hb, mix,
      Matrix.mul_add, Matrix.add_mul]
    simp only [A, B, Matrix.mul_smul, Matrix.smul_mul]
  rw [he a b ha hb, he b a hb ha, ← hs]
  rcases le_total a b with hab | hba
  · exact mix_ordered hp hp' hA hB ha hab
  rw [add_comm, add_comm (a^p)]
  exact mix_ordered hp hp' hA hB hb hba

end Lee.Taper

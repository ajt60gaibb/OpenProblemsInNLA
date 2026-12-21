import Lee.Padding
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Sharp constants at a fixed matrix order are attained. Homogeneity reduces
the optimization to a compact sphere, where the denominator never vanishes.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee
open NLA.MI20 Matrix Set
open NLA.MI20.Internal (schattenNorm_matrixAbs schattenNorm_spectralFun_of_nonneg
  schattenNorm_posSemidef spectralFun_id)
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {m n k : ℕ} {p c : ℝ}

theorem ratio_le_fixed (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) (A : Tuple m n) :
    ratio p A ≤ fixed m n p := by
  rw [fixed_eq_sharpThrough m n (zero_lt_one.trans_le hp).ne']
  exact ratio_le_sharpThrough hm hp hp' le_rfl A

theorem fixed_mono (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    Monotone (fun n => fixed m n p) := by
  intro n k hk
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨A,rfl⟩
  change ratio p A ≤ fixed m k p
  rw [fixed_eq_sharpThrough m k (zero_lt_one.trans_le hp).ne']
  exact ratio_le_sharpThrough hm hp hp' hk A

theorem fixed_bound (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) (A : Tuple m n) :
    num p A ≤ fixed m n p * den p A := by
  rcases (den_nonneg p A).eq_or_lt with h|h
  · simpa only [← h, mul_zero] using sharp_bound_Icc hm hp hp' A
  exact (div_le_iff₀ h).mp (ratio_le_fixed hm hp hp' A)

theorem fixed_isLeast (hm : 1 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ 2) (n : ℕ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ A : Tuple m n, num p A ≤ C * den p A} (fixed m n p) := by
  refine ⟨⟨(ratio_nonneg _ _).trans (ratio_le_fixed hm hp hp' (0 : Tuple m n)),
      fixed_bound hm hp hp'⟩, ?_⟩
  intro C hC
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨A,rfl⟩
  exact ratio_le_of_bound A hC.1 (hC.2 A)

theorem eq_zero_of_schattenNorm_zero {A : Matrix (Fin n) (Fin n) ℂ}
    (h : schattenNorm p A = 0) : A = 0 := by
  have h2 := schattenNorm_zero_transfer _ h (show (0:ℝ) < 2 by norm_num)
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · rw [← schattenNorm_two_sq, h2]
    simp
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm

theorem den_ne_zero {A : Tuple m n} (ha : A ≠ 0) : den p A ≠ 0 := by
  intro h
  have hs : ∑ i, matrixAbs (A i) = 0 := eq_zero_of_schattenNorm_zero h
  have hn : ∀ i ∈ Finset.univ, 0 ≤ matrixAbs (A i) := fun i _ =>
    Matrix.nonneg_iff_posSemidef.mpr (matrixAbs_posSemidef _)
  apply ha
  funext i
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [← matrixAbs_mul_self, (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs i (Finset.mem_univ _),
    Matrix.zero_mul]

theorem matrixAbs_smul_nonneg (hc : 0 ≤ c) (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixAbs (c • A) = c • matrixAbs A := by
  apply posSemidef_eq_of_sq_eq (matrixAbs_posSemidef _) ((matrixAbs_posSemidef A).smul hc)
  simp only [matrixAbs_mul_self, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul]

theorem schattenNorm_smul_nonneg (hp : 0 < p) (hc : 0 ≤ c)
    (A : Matrix (Fin n) (Fin n) ℂ) : schattenNorm p (c • A) = c * schattenNorm p A := by
  rw [← schattenNorm_matrixAbs p (c • A), matrixAbs_smul_nonneg hc,
    ← schattenNorm_matrixAbs p A]
  have h := matrixAbs_posSemidef A
  have he : c • matrixAbs A = spectralFun h.isHermitian (fun x => ((c*x : ℝ) : ℂ)) := by
    conv_lhs => rw [← spectralFun_id h.isHermitian]
    unfold spectralFun
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 3
    funext i
    simp [Complex.real_smul]
  rw [he, schattenNorm_spectralFun_of_nonneg h.isHermitian (fun x => c*x)
      (fun i => mul_nonneg hc (h.eigenvalues_nonneg i)), schattenNorm_posSemidef h]
  have hs : ∀ i, (c * h.isHermitian.eigenvalues i) ^ p =
      c ^ p * h.isHermitian.eigenvalues i ^ p := fun i =>
    Real.mul_rpow hc (h.eigenvalues_nonneg i)
  simp only [hs, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc p)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (h.eigenvalues_nonneg i) p),
    ← Real.rpow_mul hc, one_div, mul_inv_cancel₀ hp.ne', Real.rpow_one]

theorem ratio_smul_pos (hp : 0 < p) (hc : 0 < c) (A : Tuple m n) :
    ratio p (c • A) = ratio p A := by
  simp only [ratio, num, den, Pi.smul_apply, matrixAbs_smul_nonneg hc.le,
    ← Finset.smul_sum, schattenNorm_smul_nonneg hp hc.le, mul_div_mul_left _ _ hc.ne']


theorem exists_max_ratio (m n : ℕ) (hp : 0 < p) :
    ∃ A : Tuple m n, ∀ B : Tuple m n, ratio p B ≤ ratio p A := by
  by_cases ht : ∃ A : Tuple m n, A ≠ 0
  swap
  · push Not at ht
    exact ⟨0,fun B => le_of_eq (congrArg (ratio p) (ht B))⟩
  let S := Metric.sphere (0 : Tuple m n) 1
  have hn {B : Tuple m n} (hb : B ≠ 0) : ‖B‖⁻¹ • B ∈ S := by
    rw [show S = _ from rfl, Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
  obtain ⟨X,hx⟩ := ht
  have hs : S.Nonempty := ⟨_,hn hx⟩
  have h0 {B : Tuple m n} (hb : B ∈ S) : B ≠ 0 := by
    intro he
    simp [S, he] at hb
  have hc : ContinuousOn (ratio (m:=m) (n:=n) p) S :=
    (continuous_num m n hp).continuousOn.div (continuous_den m n hp).continuousOn
      fun _ h => den_ne_zero (h0 h)
  obtain ⟨A,_,ha⟩ := (isCompact_sphere _ _).exists_isMaxOn hs hc
  refine ⟨A,fun B => ?_⟩
  by_cases hb : B = 0
  · have hz : num p B = 0 := by
      simpa [num,hb] using schattenNorm_smul_nonneg hp (le_refl (0:ℝ))
        (0 : Matrix (Fin n) (Fin n) ℂ)
    exact le_trans (le_of_eq (by simp [ratio,hz])) (ratio_nonneg _ _)
  rw [← ratio_smul_pos hp (inv_pos.mpr (norm_pos_iff.mpr hb)) B]
  exact ha (hn hb)

/-- For every positive exponent the fixed-order supremum is a maximum. -/
theorem fixed_attained (m n : ℕ) (hp : 0 < p) :
    ∃ A : Tuple m n, ratio p A = fixed m n p := by
  obtain ⟨A,hA⟩ := exists_max_ratio m n hp
  refine ⟨A,?_⟩
  have hmax : IsGreatest (Set.range (ratio (m := m) (n := n) p)) (ratio p A) := by
    refine ⟨⟨A,rfl⟩,?_⟩
    rintro _ ⟨B,rfl⟩
    exact hA B
  exact hmax.csSup_eq.symm

end Lee

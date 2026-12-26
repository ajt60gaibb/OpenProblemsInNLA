import Lee.BiBound
import Lee.BiCircle
import Lee.PhaseDirection
import Lee.PhaseWave

/-!
The normalized branch cannot vanish on the bidisk, and its power
is positive on the real radius of each direction.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Phase.Bi
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {H N : ℕ} {A B : Mat N} {f : ℂ × ℂ → ℂ} {a b : ℝ}

structure Branch (H N : ℕ) (T : Mat N) (f : ℂ × ℂ → ℂ) : Prop where
  cont : ContinuousOn f (ClosedBi H)
  origin : f (0,0) = 1
  power : ∀ z ∈ ClosedBi H, f z ^ N = bidet H T z.1 z.2 ^ (deg H - k H)
  ne : ∀ z ∈ ClosedBi H, f z ≠ 0

def along (a b : ℝ) (r : ℂ) : ℂ × ℂ :=
  (((a:ℂ)+b*Complex.I)*r, ((a:ℂ)-b*Complex.I)*r)

theorem direction (hu : a^2+b^2=1) :
    ‖(a:ℂ)+b*Complex.I‖ = 1 ∧ ‖(a:ℂ)-b*Complex.I‖ = 1 := by
  constructor
  · have hh : ‖(a:ℂ)+b*Complex.I‖^2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
        sq] using hu
    nlinarith [norm_nonneg ((a:ℂ)+b*Complex.I)]
  · have hh : ‖(a:ℂ)-b*Complex.I‖^2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_sub, neg_mul_neg]
      simpa only [sq] using hu
    nlinarith [norm_nonneg ((a:ℂ)-b*Complex.I)]

theorem along_mem (H : ℕ) (hu : a^2+b^2=1) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    along a b r ∈ ClosedBi H := by
  obtain ⟨hl,hu'⟩ := direction hu
  have hR : 1 ≤ R H := le_add_of_nonneg_right (by unfold pad; positivity)
  simp only [ClosedBi, Set.mem_ofPred, along, norm_mul, hl, hu', one_mul]
  exact ⟨hr.trans hR,hr.trans hR⟩

theorem scalar_positive {x : ℝ} (hx : |x| ≤ 2) (t : ℝ) :
    0 < 1 + t^2 - t / 2 * x := by
  have hh : x^2 ≤ 4 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith [sq_nonneg (t-x/4)]

theorem spectrum_bound (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) (hu : a^2+b^2=1) (i : Fin N) :
    |(herm ha hb a b).eigenvalues i| ≤ 2 := by
  let : Nonempty (Fin N) := ⟨i⟩
  rw [← Real.norm_eq_abs]
  exact (spectrum.norm_le_norm_of_mem
    ((herm ha hb a b).eigenvalues_mem_spectrum_real i)).trans (contraction_line hna hnb hu)

theorem radial_power (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hna : ‖A‖ ≤ 1) (hnb : ‖B‖ ≤ 1) (hu : a^2+b^2=1)
    (hf : Branch H N (tmat A B) f) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    f (along a b s)^N = ((‖f (along a b s)‖:ℝ) : ℂ)^N := by
  have hs' : ‖(s:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact hs.2
  let r := rad H * s
  let D (i : Fin N) := 1 + r^2 - r/2 * (herm ha hb a b).eigenvalues i
  have hd : 0 < ∏ i, D i :=
    Finset.prod_pos fun i _ => scalar_positive (spectrum_bound ha hb hna hnb hu i) r
  have he : bidet H (tmat A B) (along a b s).1 (along a b s).2 = ((∏ i, D i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    dsimp only [along]
    rw [bidet_affine ha hb a b _ hu]
    apply Finset.prod_congr rfl
    intro i _
    simp only [D,r,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat,mul_pow]
  rw [← Complex.ofReal_pow, ← norm_pow, hf.power _ (along_mem H hu hs'), he, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, Complex.ofReal_pow]

end Lee.Phase.Bi

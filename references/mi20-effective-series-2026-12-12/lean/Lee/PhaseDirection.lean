import Lee.PhaseRoots
import Lee.PhaseCount

/-! Converting the angle zeros to real affine roots. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.Phase
open Real Lee.Cert
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {N n H : ℕ} {P : Poly} {G : Coeff n}

def Tracks (P : Poly) (G : Coeff n) : Prop :=
  ∀ t a b L θ : ℝ, a^2+b^2=1 → L*a=t → L*b=1 →
    (specialize P t).eval ((4*L*Real.cos θ : ℝ) : ℂ) =
      ((2*(2*L)^n*circle G a b θ : ℝ) : ℂ)

theorem tracks_nonzero (hP : Tracks P G) (hg : 0 < circle G 0 1 0) :
    specialize P 0 ≠ 0 := by
  intro he
  have ht := hP 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  rw [he, Polynomial.eval_zero] at ht
  have hpos : 0 < 2*(2*(1:ℝ))^n*circle G 0 1 0 := by positivity
  exact (Complex.ofReal_ne_zero.mpr hpos.ne') ht.symm

theorem affine_roots (hP : Tracks P G)
    (h : ∀ a b : ℝ, a^2+b^2=1 → ∃ w : Fin n → ℝ, Function.Injective w ∧
      ∀ i, w i ∈ Set.Ioo 0 π ∧ circle G a b (w i) = 0)
    (t : ℝ) :
    ∃ r : Fin n → ℝ, Function.Injective r ∧
      (∀ i, |r i| ≤ 4 * Real.sqrt (1 + t^2)) ∧
      ∀ i, (specialize P t).eval (r i : ℂ) = 0 := by
  let L := Real.sqrt (1 + t^2)
  have hl : 0 < L := by unfold L; positivity
  have hL : L^2 = 1 + t^2 := Real.sq_sqrt (by positivity)
  have he : (t/L)^2 + (1/L)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, one_pow, add_comm, ← hL, div_self (by positivity)]
  obtain ⟨w,hi,hw⟩ := h (t/L) (1/L) he
  refine ⟨fun i => 4*L*Real.cos (w i), ?_, ?_, ?_⟩
  · intro i j hij
    apply hi
    exact Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self (hw i).1)
      (Set.Ioo_subset_Icc_self (hw j).1) (mul_left_cancel₀ (by positivity : 4*L ≠ 0) hij)
  · intro i
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4*L)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · intro i
    rw [hP t _ _ L _ he (mul_div_cancel₀ _ hl.ne') (mul_div_cancel₀ _ hl.ne'),
      (hw i).2, mul_zero, Complex.ofReal_zero]

theorem contraction_line {A B : Mat N} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {a b : ℝ} (hab : a^2+b^2=1) : ‖a • A + b • B‖ ≤ 2 := by
  have ha : |a| ≤ 1 := by nlinarith [sq_abs a, sq_nonneg b]
  have hb : |b| ≤ 1 := by nlinarith [sq_abs b, sq_nonneg a]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul ha hA (norm_nonneg _) zero_le_one)
    (mul_le_mul hb hB (norm_nonneg _) zero_le_one)).trans (by norm_num)

end Lee.Phase

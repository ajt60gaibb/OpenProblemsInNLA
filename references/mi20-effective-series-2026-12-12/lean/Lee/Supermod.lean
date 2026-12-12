import Lee.TraceGradient

/-!
Supermodularity of positive trace powers on positive increments. Comparison
of two families of tangent inequalities avoids a differentiability premise.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Taper
open NLA.MI20 Lee.Block
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- On each subinterval use the right tangent of f and the left tangent of g.
The error telescopes and is bounded by the step size times a fixed number. -/
theorem slope_compare (f g a b : ℝ → ℝ)
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, f s + (t-s)*a s ≤ f t)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, g s + (t-s)*b s ≤ g t)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, a t ≤ b t) :
    f 1 - f 0 ≤ g 1 - g 0 := by
  by_contra! hlt
  have hd := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt ((a 1 - a 0) / ((f 1 - f 0) - (g 1 - g 0)))
  let n := k+1
  let d := (n:ℝ)⁻¹
  let x (i : ℕ) := (i:ℝ) * d
  have hn : (0:ℝ) < n := by unfold n; positivity
  have h0 : 0 < d := inv_pos.mpr hn
  have hx : x n = 1 := mul_inv_cancel₀ hn.ne'
  have he (i : ℕ) (hi : i ≤ n) : x i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) h0.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) h0.le).trans hx.le⟩
  have aux (i : ℕ) (hi : i ≤ n) :
      f (x i) - f 0 ≤ g (x i) - g 0 + d * (a (x i) - a 0) := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      have ha := hf _ (he (i+1) hi) _ (he i hi')
      have hb := hg _ (he i hi') _ (he (i+1) hi)
      have hc := mul_le_mul_of_nonneg_left (h _ (he i hi')) h0.le
      have hΔ : x (i+1) - x i = d := by unfold x; push_cast; ring
      rw [← neg_sub, hΔ] at ha
      rw [hΔ] at hb
      linarith [ih hi']
  have he' := aux n le_rfl
  rw [hx] at he'
  have hkn : (k:ℝ) < n := by exact_mod_cast Nat.lt_succ_self k
  have hh := (div_lt_iff₀ hd).mp (hk.trans hkn)
  have he'' := mul_lt_mul_of_pos_left hh h0
  rw [← mul_assoc, show d * n = 1 from inv_mul_cancel₀ hn.ne', one_mul] at he''
  linarith

variable {n : ℕ} {p : ℝ} {X A B : Matrix (Fin n) (Fin n) ℂ}

private def path (p : ℝ) (X A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) : ℝ :=
  spectralSum (fun x => x ^ p) (X+s • A)

private def slope (p : ℝ) (X A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) : ℝ :=
  p * (Matrix.trace (((X+s • A) ^ (p-1)) * A)).re

private theorem path_tangent (hp : 1 < p)
    (hx : X.PosSemidef) (ha : A.PosSemidef) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    path p X A s + (t-s) * slope p X A s ≤ path p X A t := by
  have hh := tangent hp (hx.add (ha.smul hs.1)) (hx.add (ha.smul ht.1))
  rw [add_sub_add_left_eq_sub, ← sub_smul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_left_comm p] at hh
  exact hh

/-- Adding B increases the directional derivative of the positive trace
power in any positive direction A. -/
private theorem slope_mono (hp : 1 < p) (hp' : p < 2)
    (X : Matrix (Fin n) (Fin n) ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef) (s : ℝ) :
    slope p X A s ≤ slope p (X+B) A s := by
  have h : X+s • A ≤ X+B+s • A := add_le_add_left (le_add_of_nonneg_right hb.nonneg) _
  have hr : p-1 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h' := CFC.monotone_rpow hr h
  have hpos := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h')
  have hh := NLA.MI20.Internal.trace_mul_posSemidef_re_nonneg hpos ha
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hh
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) (zero_lt_one.trans hp).le

/-- Positive matrix increments have nonnegative mixed trace difference for
powers between one and two. -/
theorem supermod (hp : 1 < p) (hp' : p < 2)
    (hx : X.PosSemidef) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    spectralSum (fun x => x ^ p) (X+A) + spectralSum (fun x => x ^ p) (X+B) ≤
      spectralSum (fun x => x ^ p) X + spectralSum (fun x => x ^ p) (X+A+B) := by
  have hh := slope_compare (path p X A) (path p (X+B) A) (slope p X A) (slope p (X+B) A)
    (path_tangent hp hx ha) (path_tangent hp (hx.add hb) ha)
    (fun s _ => slope_mono hp hp' X ha hb s)
  simp only [path, zero_smul, one_smul, add_zero, add_right_comm X B A] at hh
  linarith

end Lee.Taper

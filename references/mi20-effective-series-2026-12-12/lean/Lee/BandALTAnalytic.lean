import Lee.TraceGradient

/-! Bounded holomorphic traces of products of complex powers. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert.ALT
open NLA.MI20 NLA.MI20.Internal Lee.Block Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

def Z (ha : A.PosSemidef) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  spectralFun ha.isHermitian (fun x => cpowPos x z)

abbrev strip := Complex.HadamardThreeLines.verticalClosedStrip 0 1

structure Good (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bdd : ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ strip, ‖f z‖ ≤ c

theorem Good.const (c : ℂ) : Good (fun _ => c) :=
  ⟨differentiable_const _, ‖c‖, norm_nonneg _, fun _ _ => le_rfl⟩

theorem Good.mul {f g : ℂ → ℂ} (hf : Good f) (hg : Good g) :
    Good (fun z => f z * g z) := by
  obtain ⟨c,hc,h⟩ := hf.bdd
  obtain ⟨d,hd,h'⟩ := hg.bdd
  refine ⟨hf.diff.mul hg.diff, c*d, mul_nonneg hc hd, fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h z hz) (h' z hz) (norm_nonneg _) hc

theorem Good.sum {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} (hf : ∀ i, Good (f i)) :
    Good (fun z => ∑ i, f i z) := by
  choose c hc h using fun i => (hf i).bdd
  exact ⟨Differentiable.fun_sum fun i _ => (hf i).diff, ∑ i, c i,
    Finset.sum_nonneg fun i _ => hc i, fun z hz =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i z hz)⟩

theorem Good.cpow {f : ℂ → ℂ} (hf : Differentiable ℂ f) {L H : ℝ}
    (hb : ∀ z ∈ strip, L ≤ (f z).re ∧ (f z).re ≤ H) (x : ℝ) :
    Good (fun z => cpowPos x (f z)) := by
  refine ⟨(differentiable_cpowPos _).comp hf, ?_⟩
  by_cases hx : 0 < x
  · refine ⟨max (x ^ L) (x ^ H), (Real.rpow_nonneg hx.le _).trans (le_max_left _ _), ?_⟩
    intro z hz
    rw [norm_cpowPos, ite_eq_left hx]
    rcases le_total 1 x with hx1 | hx1
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (hb z hz).2).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (hb z hz).1).trans (le_max_left _ _)
  · exact ⟨0, le_rfl, fun z _ => by rw [norm_cpowPos, ite_eq_right hx]⟩

def GoodMat (M : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, Good (fun z => M z i j)

theorem GoodMat.mul {M N : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : GoodMat M) (g : GoodMat N) :
    GoodMat (fun z => M z * N z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Good.sum fun k => (h i k).mul (g k j)

theorem GoodMat.const (M : Matrix (Fin n) (Fin n) ℂ) : GoodMat (fun _ => M) :=
  fun _ _ => Good.const _

theorem GoodMat.trace {M : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : GoodMat M) :
    Good (fun z => Matrix.trace (M z)) :=
  Good.sum fun i => h i i

theorem GoodMat.zpow (ha : A.PosSemidef) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {L H : ℝ} (hb : ∀ z ∈ strip, L ≤ (f z).re ∧ (f z).re ≤ H) :
    GoodMat (fun z => Z ha (f z)) := by
  intro i j
  simp only [Z, spectralFun, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Good.sum fun k => ((Good.const _).mul (Good.cpow hf hb _)).mul (Good.const _)

theorem Good.interp {f : ℂ → ℂ} (h : Good f) {a b θ : ℝ}
    (ha : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ a) (hb : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ b)
    (ht : 0 < θ) (ht' : θ < 1) (he : a ≤ ‖f (θ:ℂ)‖) : a ≤ b := by
  obtain ⟨c,_,hc⟩ := h.bdd
  have hh : BddAbove (norm ∘ f '' strip) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hc z hz
  have ht'' : (θ:ℂ) ∈ strip := by
    change (θ:ℂ).re ∈ Set.Icc (0:ℝ) 1
    simpa using And.intro ht.le ht'.le
  have hline := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    f ht'' h.diff.diffContOnCl hh ha hb
  rw [Complex.ofReal_re] at hline
  by_contra! hlt
  have hb' : 0 ≤ b := (norm_nonneg _).trans (hb 1 rfl)
  have ha' := hb'.trans_lt hlt
  have hlt' := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hb' hlt ht)
    (Real.rpow_pos_of_pos ha' (1-θ))
  rw [← Real.rpow_add ha', sub_add_cancel, Real.rpow_one] at hlt'
  exact (he.trans hline).not_gt hlt'

end Lee.Cert.ALT

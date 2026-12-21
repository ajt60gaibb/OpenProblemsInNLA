import Lee.Localize
import Lee.ScaleControl

/-! Composition of the analytic inputs with the finite-dimensional proof. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Block Lee.Cost Matrix NLA.MI20
open scoped Matrix ComplexOrder
variable {m : ℕ} {p : ℝ}

theorem extension_of_local (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (fore : ToBlock p) (back : FromBlock p)
    (bands : Bands m p) (comp : ThreeTraces m p) : TraceExtension m p := by
  intro e he he' t r ht hk hr hrt test n X Y hx hy
  obtain ⟨Z,hz,hu,hv⟩ := fore n X Y hx hy
  let x : Input := ⟨n,X-Y,Z,hx.isHermitian.sub hy.isHermitian,hz⟩
  have ht0 := zero_le_one.trans ht
  have hs := score_bound hm hp he he' back bands comp ht0 hk hr hrt test x
  let M := spectralSum (fun x => x ^ p) Y + posTrace p (X-Y) + negTrace p (X-Y)
  have hc : x.budget p ≤ 5*M := scale_control hp hp' hx hy hz hu
  have hn : 0 ≤ M := by
    have hh : 0 ≤ x.budget p := Real.rpow_nonneg (Internal.schattenNorm_nonneg _ _) _
    linarith
  have hK := Paper.K_pos hm
  have h₁ : e / Paper.K m * 5 ≤ e / ((m:ℝ)+1) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hK (by positivity)]
    have hmm : (2:ℝ) ≤ m := by exact_mod_cast hm
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold Paper.K; linarith) he.le
  have h₂ := hs.trans ((mul_le_mul_of_nonneg_left hc (div_nonneg he.le hK.le)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ hn :
      e / Paper.K m * (5*M) ≤ e / ((m:ℝ)+1) * M))
  simp only [x, Input.triple, Triple.score, hu] at h₂
  unfold traceGap
  dsimp only [M] at h₂
  linarith [mul_le_mul_of_nonneg_left hv ht0]

/-- The order bound with the four local lemmas made explicit. -/
theorem logarithmic (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (fore : ToBlock p) (back : FromBlock p)
    (bands : Bands m p) (comp : ThreeTraces m p) :
    ∀ n : ℕ, 2 ≤ n →
      sharp m p ^ p - fixed m n p ^ p ≤ 10^12 * (m:ℝ)^2 / Real.log (n:ℝ) :=
  order_rate hm hp hp' (extension_of_local hm hp hp' fore back bands comp)

theorem effective_series (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (ext : TraceExtension m p) :
    let u := fun j => Direct.term m (Direct.order m j) p j
    (∀ j, 0 ≤ sharp m p - u j ∧ sharp m p - u j ≤ 3 * gridTol j) ∧
    HasSum (fun j => u (j+1) - u j) (sharp m p - u 0) ∧
    Summable (fun j => |u (j+1) - u j|) :=
  Direct.effective_of_order hm hp hp' (order_rate hm hp hp' ext)

end Lee.Cert

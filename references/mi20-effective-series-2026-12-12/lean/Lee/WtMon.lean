import Lee.WtEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
For a fixed circle weight the unweighted tangential Laplacian is triangular
on monomials, ordered by total degree in the conjugate variables.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt

private theorem bl_expand (z₀ z₁ c₀ c₁ F F₀ F₁ G₀ G₁ k : ℂ) :
    -((F * -(c₀*G₀ + c₁*G₁) + (c₁*F₀ + -c₀*F₁)*(z₁*G₀ - z₀*G₁))*k) =
    ((z₀*F₀ + z₁*F₁ + F)*(c₀*G₀ + c₁*G₁) -
      (z₀*c₀ + z₁*c₁)*(F₀*G₀ + F₁*G₁))*k := by
  ring

private def pw (a b : ℕ) (u v : ℂ) : ℂ := u^a*v^b
private def px (a b : ℕ) (u v : ℂ) : ℂ := (a:ℂ)*pw (a-1) b u v
private def py (a b : ℕ) (u v : ℂ) : ℂ := (b:ℂ)*pw a (b-1) u v

private theorem euler (a b : ℕ) (u v : ℂ) :
    u * px a b u v + v * py a b u v = ((a+b : ℕ):ℂ) * pw a b u v := by
  have h (c : ℕ) (x : ℂ) : x * (c:ℂ) * x^(c-1) = c * x^c := by
    cases c with
    | zero => simp
    | succ i => rw [Nat.add_sub_cancel, pow_succ]; ring
  simp only [px,py,pw,Nat.cast_add]
  linear_combination v^b * h a u + u^a * h b v

open Complex
open scoped ContDiff ComplexConjugate

private def pick (i : Bool) : X →L[ℝ] V :=
  if i then ContinuousLinearMap.snd ℝ V V else ContinuousLinearMap.fst ℝ V V

private theorem pT (i : Bool) (x : X) :
    pick i (T i x) = J (pick i x) := by cases i <;> rfl
private theorem pTo (i : Bool) (x : X) :
    pick (!i) (T i x) = 0 := by cases i <;> rfl
private theorem pI (i : Bool) (x : X) :
    pick i (I • x) = I • pick i x := by cases i <;> rfl

private def hpw (i : Bool) (a b : ℕ) : F :=
  fun x => pw a b (pick i x).1 (pick i x).2

private def apw (i : Bool) (a b : ℕ) : F := fun x => conj (hpw i a b x)

private theorem dhpw (i : Bool) (a b : ℕ) :
    Differentiable ℝ (hpw i a b) := by unfold hpw pw; fun_prop

private theorem dapw (i : Bool) (a b : ℕ) :
    Differentiable ℝ (apw i a b) := by unfold apw; exact conjCLE.differentiable.comp (dhpw i a b)

private theorem D_hpw (i : Bool) (a b : ℕ) (x h : X) :
    fderiv ℝ (hpw i a b) x h = (pick i h).1 * px a b (pick i x).1 (pick i x).2 +
      (pick i h).2 * py a b (pick i x).1 (pick i x).2 := by
  let u := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (pick i)
  let v := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (pick i)
  change fderiv ℝ (fun y => (u y)^a * (v y)^b) x h = _
  rw [fderiv_fun_mul (c := fun y => u y ^ a) (d := fun y => v y ^ b) (x := x) (u.differentiableAt.pow a) (v.differentiableAt.pow b),
    fderiv_fun_pow _ u.differentiableAt, fderiv_fun_pow _ v.differentiableAt,
    u.fderiv, v.fderiv]
  have hfst (z : V) : ContinuousLinearMap.fst ℝ ℂ ℂ z = z.1 := rfl
  have hsnd (z : V) : ContinuousLinearMap.snd ℝ ℂ ℂ z = z.2 := rfl
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, u, v, ContinuousLinearMap.comp_apply, hfst, hsnd, px, py, pw]
  ring

private theorem D_conj (f : F) (hf : Differentiable ℝ f) (x h : X) :
    fderiv ℝ (fun y => conj (f y)) x h = conj (fderiv ℝ f x h) := by
  change fderiv ℝ (conjCLE ∘ f) x h = _
  rw [fderiv_comp _ conjCLE.differentiableAt (hf x), conjCLE.fderiv]
  rfl

private theorem mhB_formula (i : Bool) (f : F) (hf : Differentiable ℝ f) (x : X) :
    B i f x = (fderiv ℝ f x (T i x) - I * fderiv ℝ f x (I • T i x)) / 2 := by
  norm_num [B, L, D_conj _ hf, sub_eq_add_neg]
  rw [show conj (2:ℂ) = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]

private theorem mhB_mul (i : Bool) (f g : F) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : X) :
    B i (f * g) x = f x * B i g x + B i f x * g x := by
  simp only [mhB_formula _ _ (hf.mul hg), mhB_formula _ _ hf, mhB_formula _ _ hg,
    fderiv_mul (hf x) (hg x), add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem mhL_mul (i : Bool) (f g : F) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : X) :
    L i (f * g) x = f x * L i g x + L i f x * g x := by
  simp only [L, fderiv_mul (hf x) (hg x), add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem mhB_sub (i : Bool) (f g : F) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : X) :
    B i (f - g) x = B i f x - B i g x := by
  simp only [mhB_formula _ _ (hf.sub hg), mhB_formula _ _ hf, mhB_formula _ _ hg,
    fderiv_sub (hf x) (hg x), sub_apply]
  ring

private theorem mhB_const (i : Bool) (a : ℂ) (x : X) :
    B i (fun _ => a) x = 0 := by
  simp [B, L]

private theorem D_hpw_I (i : Bool) (a b : ℕ) (x h : X) :
    fderiv ℝ (hpw i a b) x (I • h) = I * fderiv ℝ (hpw i a b) x h := by
  simp only [D_hpw, pI, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem Lhpw (i j : Bool) (a b : ℕ) (x : X) :
    L j (hpw i a b) x = 0 := by
  rw [L, D_hpw_I, ← mul_assoc, Complex.I_mul_I]
  ring

private theorem Bapw (i j : Bool) (a b : ℕ) (x : X) :
    B j (apw i a b) x = 0 := by
  simp [B, apw, Lhpw]

private theorem Bhpw (i j : Bool) (a b : ℕ) (x : X) :
    B j (hpw i a b) x = fderiv ℝ (hpw i a b) x (T j x) := by
  rw [mhB_formula _ _ (dhpw i a b), D_hpw_I, ← mul_assoc, Complex.I_mul_I]
  ring

private theorem Lapw (i j : Bool) (a b : ℕ) (x : X) :
    L j (apw i a b) x = conj (fderiv ℝ (hpw i a b) x (T j x)) := by
  rw [← Bhpw, B]
  simp; rfl

private theorem Bhpw_opp (i : Bool) (a b : ℕ) (x : X) :
    B i (hpw (!i) a b) x = 0 := by
  rw [Bhpw, D_hpw, pTo]
  simp

private theorem Lapw_opp (i : Bool) (a b : ℕ) (x : X) :
    L i (apw (!i) a b) x = 0 := by
  rw [Lapw, D_hpw, pTo]
  simp

private def ax (i : Bool) (c d : ℕ) : F :=
  (fun _ => (c:ℂ)) * apw i (c-1) d
private def ay (i : Bool) (c d : ℕ) : F :=
  (fun _ => (d:ℂ)) * apw i c (d-1)
private theorem dax (i : Bool) (c d : ℕ) : Differentiable ℝ (ax i c d) :=
  (differentiable_const _).mul (dapw i (c-1) d)
private theorem day (i : Bool) (c d : ℕ) : Differentiable ℝ (ay i c d) :=
  (differentiable_const _).mul (dapw i c (d-1))
private theorem Bax (i : Bool) (c d : ℕ) (x : X) : B i (ax i c d) x = 0 := by
  rw [ax, mhB_mul _ _ _ (differentiable_const _) (dapw _ _ _), Bapw, mhB_const]
  ring
private theorem Bay (i : Bool) (c d : ℕ) (x : X) : B i (ay i c d) x = 0 := by
  rw [ay, mhB_mul _ _ _ (differentiable_const _) (dapw _ _ _), Bapw, mhB_const]
  ring

private theorem Lapw_self (i : Bool) (c d : ℕ) :
    L i (apw i c d) = hpw i 0 1 * ax i c d - hpw i 1 0 * ay i c d := by
  funext x
  rw [Lapw, D_hpw, pT]
  simp [J, px, py, ax, ay, hpw, apw, pw, sub_eq_add_neg]

private theorem dLapw (i : Bool) (c d : ℕ) : Differentiable ℝ (L i (apw i c d)) := by
  rw [Lapw_self]
  exact ((dhpw i 0 1).mul (dax i c d)).sub ((dhpw i 1 0).mul (day i c d))

private theorem BLapw (i : Bool) (c d : ℕ) (x : X) :
    B i (L i (apw i c d)) x =
      -(conj (pick i x).1 * ax i c d x + conj (pick i x).2 * ay i c d x) := by
  rw [Lapw_self, mhB_sub _ _ _ ((dhpw i 0 1).mul (dax _ _ _)) ((dhpw i 1 0).mul (day _ _ _)),
    mhB_mul _ _ _ (dhpw _ _ _) (dax _ _ _), mhB_mul _ _ _ (dhpw _ _ _) (day _ _ _),
    Bax, Bay, Bhpw, Bhpw, D_hpw, D_hpw, pT]
  simp [J, px, py, pw, sub_eq_add_neg, add_comm]

private def monoAt (i : Bool) (a b c d : ℕ) : F :=
  hpw i a b * apw i c d
private theorem dmonoAt (i : Bool) (a b c d : ℕ) : Differentiable ℝ (monoAt i a b c d) :=
  (dhpw i a b).mul (dapw i c d)
private theorem monoAt_app (i : Bool) (a b c d : ℕ) (x : X) :
    monoAt i a b c d x = oneMon a b c d (pick i x) := by
  simp [monoAt, apw, hpw, pw, oneMon]
private theorem Lmono_opp (i : Bool) (a b c d : ℕ) (x : X) :
    L i (monoAt (!i) a b c d) x = 0 := by
  rw [monoAt, mhL_mul i _ _ (dhpw _ _ _) (dapw _ _ _), Lhpw, Lapw_opp]
  ring
private theorem Bmono_opp (i : Bool) (a b c d : ℕ) (x : X) :
    B i (monoAt (!i) a b c d) x = 0 := by
  rw [monoAt, mhB_mul i _ _ (dhpw _ _ _) (dapw _ _ _), Bhpw_opp, Bapw]
  ring

private theorem Lmono (i : Bool) (a b c d e f g h : ℕ) :
    L i (monoAt i a b c d * monoAt (!i) e f g h) =
      hpw i a b * L i (apw i c d) * monoAt (!i) e f g h := by
  funext x
  rw [mhL_mul i _ _ (dmonoAt _ _ _ _ _) (dmonoAt _ _ _ _ _), Lmono_opp, monoAt,
    mhL_mul i _ _ (dhpw _ _ _) (dapw _ _ _), Lhpw]
  simp

private theorem unit_pick (i : Bool) (x : X) (hx : x ∈ U) :
    (pick i x).1 * conj (pick i x).1 + (pick i x).2 * conj (pick i x).2 = 1 := by
  have hh : ‖(pick i x).1‖^2 + ‖(pick i x).2‖^2 = 1 := by
    cases i
    · exact hx.1
    · exact hx.2
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, hh, Complex.ofReal_one]

private theorem eulerbar (i : Bool) (c d : ℕ) (x : X) :
    conj (pick i x).1 * ax i c d x + conj (pick i x).2 * ay i c d x =
      ((c+d:ℕ):ℂ) * apw i c d x := by
  simpa only [ax, ay, apw, hpw, Pi.mul_apply, px, py, map_add, map_mul, map_natCast] using
    congrArg (conj : ℂ → ℂ) (euler c d (pick i x).1 (pick i x).2)

private theorem BLmono (i : Bool) (a b c d e f g h : ℕ) (x : X) (hx : x ∈ U) :
    -B i (L i (monoAt i a b c d * monoAt (!i) e f g h)) x =
      ((((a+b+1)*(c+d):ℕ):ℂ) * monoAt i a b c d x -
        (a:ℂ)*c * monoAt i (a-1) b (c-1) d x -
        (b:ℂ)*d * monoAt i a (b-1) c (d-1) x) * monoAt (!i) e f g h x := by
  rw [Lmono, mhB_mul _ _ _ ((dhpw i a b).mul (dLapw i c d)) (dmonoAt _ _ _ _ _),
    Bmono_opp, mul_zero, zero_add, mhB_mul _ _ _ (dhpw i a b) (dLapw i c d),
    BLapw, Bhpw, D_hpw, pT]
  have hL : L i (apw i c d) x = (pick i x).2 * ax i c d x - (pick i x).1 * ay i c d x := by
    rw [Lapw_self]
    simp [hpw, pw]
  rw [hL]
  simp only [J]
  rw [bl_expand, unit_pick i x hx, euler, eulerbar]
  simp only [px, py, ax, ay, monoAt, hpw, Pi.mul_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

def monEnergy (a b c d : ℕ) := (a+b+1)*(c+d)

theorem lap_mon (a b c d e f g h : ℕ) (x : X) (hx : x ∈ U) :
    lap (mon a b c d e f g h) x =
      ((monEnergy a b c d + monEnergy e f g h : ℕ):ℂ) * mon a b c d e f g h x -
      ((a:ℂ)*c * mon (a-1) b (c-1) d e f g h x +
       (b:ℂ)*d * mon a (b-1) c (d-1) e f g h x +
       (e:ℂ)*g * mon a b c d (e-1) f (g-1) h x +
       (f:ℂ)*h * mon a b c d e (f-1) g (h-1) x) := by
  have h0 : mon a b c d e f g h = monoAt false a b c d * monoAt (!false) e f g h := by
    funext y
    rw [Pi.mul_apply, monoAt_app, monoAt_app]
    rfl
  have h1 : mon a b c d e f g h = monoAt true e f g h * monoAt (!true) a b c d := by
    rw [mul_comm]
    exact h0
  rw [lap, sub_eq_add_neg]
  conv_lhs => lhs; rw [h0, BLmono _ _ _ _ _ _ _ _ _ x hx]
  conv_lhs => rhs; rw [h1, BLmono _ _ _ _ _ _ _ _ _ x hx]
  simp only [monoAt_app, mon, Bool.not_false, Bool.not_true, monEnergy, Nat.cast_add,
    show pick false x = x.1 from rfl, show pick true x = x.2 from rfl]
  ring

theorem smooth_homog {n : ℕ} (G : Coeff n) : Smooth (homog G) := by
  have hh : ContDiff ℝ ∞ (homog G) := by unfold homog; fun_prop
  exact fun _ _ => hh.contDiffAt

theorem L_homog (i : Bool) {n : ℕ} (G : Coeff n) {z : X} (_hz : z ∈ U) :
    L i (homog G) z = 0 := by
  have hh : Differentiable ℂ (homog G) := by unfold homog; fun_prop
  exact L_holo i (hh z)

private theorem mon_scale {t : ℂ} (ht : ‖t‖ = 1) (a b c d n : ℕ)
    (he : a+b = n+c+d) (z : V) :
    oneMon a b c d (t • z) = t^n * oneMon a b c d z := by
  have ht' : t * conj t = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; simp
  have h : t^a * t^b * (conj t^c * conj t^d) = t^n := by
    rw [← pow_add, ← pow_add, he, add_assoc n, pow_add, mul_assoc, ← mul_pow, ht', one_pow, mul_one]
  simp only [oneMon, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, map_mul]
  rw [← h]
  ring

private theorem eqMon (n a b c d e f g h : ℕ) (h1 : a+b = n+c+d) (h2 : e+f = n+g+h) :
    Equiv n (mon a b c d e f g h) := by
  intro t s ht hs x _
  rw [mon, mon, mon_scale ht _ _ _ _ _ h1, mon_scale hs _ _ _ _ _ h2]
  ring

theorem equiv_homog {n : ℕ} (G : Coeff n) : Equiv n (homog G) := by
  intro t s _ _ x _
  rw [homog, homog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h (u : ℂ) (i : Fin (n+1)) : u^n = u^(n-i.val) * u^i.val :=
    by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  rw [h t c, h s d]
  ring

private theorem smMon (a b c d e f g h : ℕ) :
    Smooth (mon a b c d e f g h) := by
  have hs (i : Bool) (u v : ℕ) : Smooth (hpw i u v) :=
    fun _ _ => (show ContDiff ℝ ∞ (hpw i u v) by unfold hpw pw; fun_prop).contDiffAt
  have hmon (i : Bool) (a b c d : ℕ) : Smooth (monoAt i a b c d) :=
    (hs i a b).mul (hs i c d).conj
  have h0 : mon a b c d e f g h = monoAt false a b c d * monoAt true e f g h := by
    funext y
    rw [Pi.mul_apply, monoAt_app, monoAt_app]
    rfl
  rw [h0]
  exact (hmon _ _ _ _ _).mul (hmon _ _ _ _ _)

/-- The sum of the unweighted Laplacian range and homogeneous holomorphic
polynomials, with equality required only on the two spheres. -/
def Decomposes (n : ℕ) (u : F) : Prop :=
  ∃ (v : F) (G : Coeff n), Smooth v ∧ Equiv n v ∧ Set.EqOn u (lap v + homog G) U

variable {n : ℕ} {u v : F}

theorem Decomposes.add (hu : Decomposes n u) (hv : Decomposes n v) :
    Decomposes n (u+v) := by
  obtain ⟨a,A,ha,ea,hua⟩ := hu
  obtain ⟨b,B,hb,eb,hvb⟩ := hv
  refine ⟨a+b,A+B,ha.add hb,ea.add eb,?_⟩
  intro x hx
  have he : homog (A+B) x = homog A x + homog B x := by
    simp [homog, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [Pi.add_apply, hua hx, hvb hx, he, lap_add ha hb hx]
  ring

theorem Decomposes.smul (hu : Decomposes n u) (r : ℂ) : Decomposes n (r • u) := by
  obtain ⟨a,A,ha,ea,hua⟩ := hu
  refine ⟨r • a,r • A,ha.smul r,ea.smul r,?_⟩
  intro x hx
  have he : homog (r • A) x = r * homog A x := by
    simp only [homog, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  simp only [Pi.smul_apply, smul_eq_mul, hua hx, Pi.add_apply, he, lap_smul r ha hx, mul_add]

private theorem lap0 (x : X) : lap 0 x = 0 := by
  have h (i : Bool) : L i 0 = 0 := by
    funext y
    exact L_const i 0 y
  rw [lap, h, h]
  change -B false (fun _ => 0) x - B true (fun _ => 0) x = 0
  rw [B_const, B_const, neg_zero, sub_zero]

theorem Decomposes.zero (n : ℕ) : Decomposes n 0 := by
  refine ⟨0,0,Smooth.zero,Equiv.zero n,?_⟩
  intro x _
  simp [lap0,homog]

private theorem dec_lap (hu : Smooth u) (eu : Equiv n u) : Decomposes n (lap u) := by
  refine ⟨u,0,hu,eu,?_⟩
  intro x _
  simp [homog]

private theorem holDec (a b e f : ℕ) (h1 : a+b = n) (h2 : e+f = n) :
    Decomposes n (mon a b 0 0 e f 0 0) := by
  let i : Fin (n+1) := ⟨b,by omega⟩
  let j : Fin (n+1) := ⟨f,by omega⟩
  let G : Coeff n := Matrix.of fun c d => if c = i then if d = j then 1 else 0 else 0
  refine ⟨0,G,Smooth.zero,Equiv.zero n,?_⟩
  intro x _
  have hi : n - i.val = a := by dsimp [i]; omega
  have hj : n - j.val = e := by dsimp [j]; omega
  simp [mon, oneMon, homog, G, lap0, hi, hj, ite_mul]
  rfl

private theorem dec_lower (j k : ℕ) (h : 0 < j → 0 < k → Decomposes n u) :
    Decomposes n (((j:ℂ)*k) • u) := by
  rcases Nat.eq_zero_or_pos j with hj|hj
  · simpa [hj] using Decomposes.zero n
  rcases Nat.eq_zero_or_pos k with hk|hk
  · simpa [hk] using Decomposes.zero n
  exact (h hj hk).smul _

private theorem dec_step (hu : Smooth u) (eu : Equiv n u)
    {r : ℕ} (hr : 0 < r) (hv : Decomposes n v)
    (h : ∀ x ∈ U, lap u x = (r:ℂ)*u x - v x) : Decomposes n u := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨a,A,ha,ea,hua⟩ := ((dec_lap hu eu).add hv).smul ((r:ℂ)⁻¹)
  refine ⟨a,A,ha,ea,?_⟩
  intro x hx
  rw [← hua hx]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h x hx, sub_add_cancel,
    inv_mul_cancel_left₀ hn]

/-- Invert the triangular formula by induction on the total degree in
the conjugate variables. Terms of degree zero are already holomorphic. -/
theorem mon_decomp (n a b c d e f g h : ℕ) (h1 : a+b = n+c+d) (h2 : e+f = n+g+h) :
    ∃ (v : F) (G : Coeff n), Smooth v ∧ Equiv n v ∧
      Set.EqOn (mon a b c d e f g h) (lap v + homog G) U := by
  change Decomposes n (mon a b c d e f g h)
  suffices hh : ∀ l a b c d e f g h : ℕ, c+d+g+h ≤ l → a+b = n+c+d → e+f = n+g+h →
      Decomposes n (mon a b c d e f g h) from hh _ _ _ _ _ _ _ _ _ le_rfl h1 h2
  intro l
  induction l with
  | zero =>
    intro a b c d e f g h hl h1 h2
    rw [show c = 0 by omega, show d = 0 by omega, show g = 0 by omega, show h = 0 by omega]
    exact holDec _ _ _ _ (by omega) (by omega)
  | succ l ih =>
    intro a b c d e f g h hl h1 h2
    by_cases hz : c+d+g+h = 0
    · exact ih _ _ _ _ _ _ _ _ (by omega) h1 h2
    have hr : 0 < monEnergy a b c d + monEnergy e f g h := by
      unfold monEnergy
      rcases Nat.eq_zero_or_pos (c+d) with he|he
      · exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (show 0 < g+h by omega))
      · exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) he) _
    have h₀ := dec_lower (n:=n) (u := mon (a-1) b (c-1) d e f g h) a c
      (fun _ _ => ih _ _ _ _ _ _ _ _ (by omega) (by omega) h2)
    have h₁ := dec_lower (n:=n) (u := mon a (b-1) c (d-1) e f g h) b d
      (fun _ _ => ih _ _ _ _ _ _ _ _ (by omega) (by omega) h2)
    have h₂ := dec_lower (n:=n) (u := mon a b c d (e-1) f (g-1) h) e g
      (fun _ _ => ih _ _ _ _ _ _ _ _ (by omega) h1 (by omega))
    have h₃ := dec_lower (n:=n) (u := mon a b c d e (f-1) g (h-1)) f h
      (fun _ _ => ih _ _ _ _ _ _ _ _ (by omega) h1 (by omega))
    refine dec_step (smMon _ _ _ _ _ _ _ _) (eqMon _ _ _ _ _ _ _ _ _ h1 h2) hr
      (((h₀.add h₁).add h₂).add h₃) ?_
    intro x hx
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using lap_mon a b c d e f g h x hx

end Lee.Phase.Wt

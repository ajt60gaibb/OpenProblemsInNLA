import Lee.Model
import Mathlib.Algebra.Order.Group.Multiset

/-!
Mass identities for finite lists of spectral values. Scaling the positive
spectrum by 1/b and repeating it b times multiplies its mass by b^(1-p).
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair

theorem mass_add (p : ℝ) (P N : Multiset ℝ) : mass p (P+N) = mass p P + mass p N := by
  simp [mass]

private theorem left_mass (p : ℝ) {a : ℝ} (ha : 0 < a) {N : Multiset ℝ} (h : Positive N) :
    mass p (N.map fun x => a*x) = a^p * mass p N := by
  induction N using Multiset.induction_on with
  | empty => simp [mass]
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have hs : Positive s := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons]
    simp only [mass, Multiset.map_cons, Multiset.sum_cons, mul_add, Real.mul_rpow ha.le hx.le]
    exact congrArg (_ + ·) (ih hs)

theorem mass_prod (p : ℝ) {P N : Multiset ℝ} (h : Positive P) (h' : Positive N) :
    mass p (prod P N) = mass p P * mass p N := by
  induction P using Multiset.induction_on with
  | empty => simp [prod, mass]
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have hs : Positive s := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    change mass p ((x ::ₘ s).bind fun a => N.map fun y => a*y) = _
    rw [Multiset.cons_bind, mass_add, left_mass p hx h']
    rw [show (s.bind fun a => N.map fun y => a*y) = prod s N by rfl, ih hs]
    simp [mass, add_mul]

private theorem div_rpow_right (p x : ℝ) {b : ℝ} (hb : 0 < b) :
    (x/b)^p = x^p / b^p := by
  rcases le_or_gt 0 x with hx|hx
  · exact Real.div_rpow hx hb.le _
  rw [Real.rpow_def_of_neg (div_neg_of_neg_of_pos hx hb), Real.rpow_def_of_neg hx,
      Real.rpow_def_of_pos hb, Real.log_div hx.ne hb.ne', sub_mul, Real.exp_sub]
  ring

private theorem scale_mass (p : ℝ) {b : ℝ} (hb : 0 < b) (P : Multiset ℝ) :
    mass p (P.map fun x => x/b) = mass p P / b^p := by
  induction P using Multiset.induction_on with
  | empty => simp [mass]
  | cons x s ih =>
    simp only [mass, Multiset.map_cons, Multiset.sum_cons, add_div, div_rpow_right p x hb]
    exact congrArg (_ + ·) ih

private theorem mass_nsmul (p : ℝ) (b : ℕ) (P : Multiset ℝ) :
    mass p (b • P) = (b:ℝ) * mass p P := by
  induction b with
  | zero => simp [mass]
  | succ b ih =>
    rw [succ_nsmul, mass_add, ih, Nat.cast_succ, add_mul, one_mul]

theorem mass_expand (p : ℝ) {b : ℕ} (hb : 0 < b) (P : Multiset ℝ) :
    mass p (expand b P) = (b:ℝ)^(1-p) * mass p P := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [expand, mass_nsmul, scale_mass p hb', Real.rpow_sub hb', Real.rpow_one]
  ring

theorem Positive.expand_pos {b : ℕ} (hb : 0 < b) {P : Multiset ℝ} (h : Positive P) :
    Positive (expand b P) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hx)
  exact div_pos (h _ hy) (by exact_mod_cast hb)

theorem Positive.prod_pos {P N : Multiset ℝ} (h : Positive P) (h' : Positive N) :
    Positive (prod P N) := by
  intro x hx
  obtain ⟨a,ha,hm⟩ := Multiset.mem_bind.mp hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hm
  exact mul_pos (h _ ha) (h' _ hy)

theorem mass_positive {p : ℝ} {P : Multiset ℝ} (h : Positive P) (hne : P ≠ 0) :
    0 < mass p P := by
  induction P using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have hs : Positive s := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have hs' : 0 ≤ mass p s := by
      by_cases he : s = 0
      · simp [he,mass]
      exact (ih hs he).le
    simp only [mass, Multiset.map_cons, Multiset.sum_cons]
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _) hs'

theorem expand_card (b : ℕ) (P : Multiset ℝ) : (expand b P).card = b * P.card := by
  simp [expand, Multiset.card_nsmul]

end Lee.Pair

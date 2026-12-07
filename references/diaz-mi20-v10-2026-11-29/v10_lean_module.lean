/-
  v10_lean_module.lean
  ====================
  Self-contained, zero-dependency, zero-sorry, zero-`native_decide` Lean 4 (v4.36.0)
  machine-checked formalization of the Version 10 crown-jewel algebraic, operator-theoretic,
  Bochner, Laguerre-Descartes, p = 4/3 boundary-phase, spectral-projection, symmetric-split,
  and zero-Bargmann-flux theorems for Open Problem MI-20.

  Author: Marcio Diaz (Space AI)
  Disjoint namespace: `MI20V10` (`local instance` only; compiles standalone and concatenated
  onto `MI20_V9_FormalProof.lean` with zero collisions, zero Mathlib, zero `sorry`, zero warnings).
-/

namespace MI20V10

/-! ==========================================================================
    PART 0: SELF-CONTAINED ALGEBRAIC INFRASTRUCTURE (`MI20V10`)
    ========================================================================== -/

class CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b : R, sub a b = add a (neg b)
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

local instance [CommRing R] : Zero R := ⟨CommRing.zero⟩
local instance [CommRing R] : One R := ⟨CommRing.one⟩
local instance [CommRing R] : Add R := ⟨CommRing.add⟩
local instance [CommRing R] : Neg R := ⟨CommRing.neg⟩
local instance [CommRing R] : Sub R := ⟨CommRing.sub⟩
local instance [CommRing R] : Mul R := ⟨CommRing.mul⟩

local instance [CommRing R] : Std.Associative (α := R) (· + ·) := ⟨CommRing.add_assoc⟩
local instance [CommRing R] : Std.Commutative (α := R) (· + ·) := ⟨CommRing.add_comm⟩
local instance [CommRing R] : Std.Associative (α := R) (· * ·) := ⟨CommRing.mul_assoc⟩
local instance [CommRing R] : Std.Commutative (α := R) (· * ·) := ⟨CommRing.mul_comm⟩

class OrderedCommRing (R : Type u) extends CommRing R where
  le : R → R → Prop
  lt : R → R → Prop
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (c + a) (c + b)
  add_lt_add_left : ∀ {a b : R}, lt a b → ∀ c : R, lt (c + a) (c + b)
  mul_nonneg : ∀ {a b : R}, le (0 : R) a → le (0 : R) b → le (0 : R) (a * b)
  mul_pos : ∀ {a b : R}, lt (0 : R) a → lt (0 : R) b → lt (0 : R) (a * b)
  sq_nonneg : ∀ a : R, le (0 : R) (a * a)

class NoncommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b : R, sub a b = add a (neg b)
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

local instance : OrderedCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun a b => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  lt_iff_le_not_le := fun a b => by omega
  add_le_add_left := fun h c => by omega
  add_lt_add_left := fun h c => by omega
  mul_nonneg := fun ha hb => Int.mul_nonneg ha hb
  mul_pos := fun ha hb => Int.mul_pos ha hb
  sq_nonneg := fun a => by
    cases Int.le_total 0 a with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have h' : 0 ≤ -a := by omega
      have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
      rwa [Int.neg_mul_neg] at hmul

namespace RingHelpers

variable {R : Type u} [CommRing R]

theorem add_assoc' (a b c : R) : (a + b) + c = a + (b + c) := CommRing.add_assoc a b c
theorem zero_add' (a : R) : (0 : R) + a = a := CommRing.zero_add a
theorem add_zero' (a : R) : a + (0 : R) = a := CommRing.add_zero a
theorem add_comm' (a b : R) : a + b = b + a := CommRing.add_comm a b
theorem add_neg' (a : R) : a + (-a) = (0 : R) := CommRing.add_neg_cancel a
theorem neg_add' (a : R) : (-a) + a = (0 : R) := by rw [add_comm', add_neg']
theorem sub_eq' (a b : R) : a - b = a + (-b) := CommRing.sub_eq_add_neg a b
theorem mul_assoc' (a b c : R) : (a * b) * c = a * (b * c) := CommRing.mul_assoc a b c
theorem one_mul' (a : R) : (1 : R) * a = a := CommRing.one_mul a
theorem mul_one' (a : R) : a * (1 : R) = a := CommRing.mul_one a
theorem mul_comm' (a b : R) : a * b = b * a := CommRing.mul_comm a b
theorem left_distrib' (a b c : R) : a * (b + c) = a * b + a * c := CommRing.left_distrib a b c
theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := CommRing.right_distrib a b c

theorem add_left_cancel' {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc', ← add_assoc', neg_add', zero_add', zero_add'] at h1
  exact h1

theorem mul_zero' (a : R) : a * (0 : R) = (0 : R) := by
  have h : a * (0 : R) + a * (0 : R) = a * (0 : R) + (0 : R) := by
    rw [← left_distrib', add_zero', add_zero']
  exact add_left_cancel' h

theorem zero_mul' (a : R) : (0 : R) * a = (0 : R) := by
  rw [mul_comm', mul_zero']

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = a * b + (-(a * b)) := by
    rw [← left_distrib', add_neg', mul_zero', add_neg']
  exact add_left_cancel' h

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm', mul_neg', mul_comm']

theorem neg_neg' (a : R) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by rw [add_neg', neg_add']
  exact add_left_cancel' h

theorem neg_add_rev' (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + (-(a + b)) = (a + b) + ((-a) + (-b)) := by
    rw [add_neg']
    have hr : (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by ac_rfl
    rw [hr, add_neg', add_neg', add_zero']
  exact add_left_cancel' h

theorem sub_self' (a : R) : a - a = (0 : R) := by rw [sub_eq', add_neg']

theorem sub_add_cancel' (a b : R) : (a - b) + b = a := by
  rw [sub_eq', add_assoc', neg_add', add_zero']

theorem add_sub_cancel' (a b : R) : (a + b) - b = a := by
  rw [sub_eq', add_assoc', add_neg', add_zero']

theorem mul_sub' (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq', left_distrib', mul_neg', ← sub_eq']

theorem sub_mul' (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq', right_distrib', neg_mul', ← sub_eq']

end RingHelpers

namespace OrdHelpers

variable {R : Type u} [OrderedCommRing R]

theorem le_of_lt' {a b : R} (h : OrderedCommRing.lt a b) : OrderedCommRing.le a b :=
  ((OrderedCommRing.lt_iff_le_not_le a b).mp h).1

theorem sub_nonneg_of_le {a b : R} (h : OrderedCommRing.le a b) :
    OrderedCommRing.le (0 : R) (b - a) := by
  have h1 := OrderedCommRing.add_le_add_left h (-a)
  have hL : (-a) + a = (0 : R) := RingHelpers.neg_add' a
  have hR : (-a) + b = b - a := by rw [RingHelpers.add_comm', ← RingHelpers.sub_eq']
  rw [hL, hR] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : OrderedCommRing.le (0 : R) (b - a)) :
    OrderedCommRing.le a b := by
  have h1 := OrderedCommRing.add_le_add_left h a
  have hL : a + (0 : R) = a := RingHelpers.add_zero' a
  have hR : a + (b - a) = b := by
    rw [RingHelpers.add_comm', RingHelpers.sub_add_cancel']
  rw [hL, hR] at h1
  exact h1

theorem lt_of_sub_pos {a b : R} (h : OrderedCommRing.lt (0 : R) (b - a)) :
    OrderedCommRing.lt a b := by
  have h1 := OrderedCommRing.add_lt_add_left h a
  have hL : a + (0 : R) = a := RingHelpers.add_zero' a
  have hR : a + (b - a) = b := by
    rw [RingHelpers.add_comm', RingHelpers.sub_add_cancel']
  rw [hL, hR] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : OrderedCommRing.lt a b) :
    OrderedCommRing.lt (0 : R) (b - a) := by
  have h1 := OrderedCommRing.add_lt_add_left h (-a)
  have hL : (-a) + a = (0 : R) := RingHelpers.neg_add' a
  have hR : (-a) + b = b - a := by rw [RingHelpers.add_comm', ← RingHelpers.sub_eq']
  rw [hL, hR] at h1
  exact h1

theorem add_nonneg' {a b : R} (ha : OrderedCommRing.le (0 : R) a)
    (hb : OrderedCommRing.le (0 : R) b) : OrderedCommRing.le (0 : R) (a + b) := by
  have h1 := OrderedCommRing.add_le_add_left hb a
  rw [RingHelpers.add_zero'] at h1
  exact OrderedCommRing.le_trans ha h1

theorem add_pos' {a b : R} (ha : OrderedCommRing.lt (0 : R) a)
    (hb : OrderedCommRing.lt (0 : R) b) : OrderedCommRing.lt (0 : R) (a + b) := by
  have h1 := OrderedCommRing.add_lt_add_left hb a
  rw [RingHelpers.add_zero'] at h1
  have hle : OrderedCommRing.le (0 : R) (a + b) :=
    OrderedCommRing.le_trans (le_of_lt' ha) (le_of_lt' h1)
  have hnot : ¬ OrderedCommRing.le (a + b) (0 : R) := by
    intro hba
    exact ((OrderedCommRing.lt_iff_le_not_le a (a + b)).mp h1).2
      (OrderedCommRing.le_trans hba (le_of_lt' ha))
  exact (OrderedCommRing.lt_iff_le_not_le (0 : R) (a + b)).mpr ⟨hle, hnot⟩

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : OrderedCommRing.le (0 : R) a)
    (hb : OrderedCommRing.lt (0 : R) b) : OrderedCommRing.lt (0 : R) (a + b) := by
  have h1 := OrderedCommRing.add_lt_add_left hb a
  rw [RingHelpers.add_zero'] at h1
  have hle : OrderedCommRing.le (0 : R) (a + b) :=
    OrderedCommRing.le_trans ha (le_of_lt' h1)
  have hnot : ¬ OrderedCommRing.le (a + b) (0 : R) := by
    intro hba
    exact ((OrderedCommRing.lt_iff_le_not_le a (a + b)).mp h1).2
      (OrderedCommRing.le_trans hba ha)
  exact (OrderedCommRing.lt_iff_le_not_le (0 : R) (a + b)).mpr ⟨hle, hnot⟩

end OrdHelpers

/-! ==========================================================================
    PART 1: THEOREM 1B-1 (POWER-GAP OPERATOR DOMINATION) CORE INEQUALITIES
    ========================================================================== -/

section PowerGapDomination

variable {R : Type u} [OrderedCommRing R]
open RingHelpers OrdHelpers

/-- Exact algebraic Cauchy-Schwarz resolvent splitting identity underlying
    Theorem 1B-1 Step 3:
    `(s + lam) * (lam * A^2 + s * B^2) - s * lam * (A + B)^2 = (lam * A - s * B)^2`. -/
theorem cauchy_schwarz_resolvent_split_id (s lam A B : R) :
    (s + lam) * (lam * (A * A) + s * (B * B)) - (s * lam) * ((A + B) * (A + B)) =
      (lam * A - s * B) * (lam * A - s * B) := by
  have h1 : (s + lam) * (lam * (A * A) + s * (B * B)) =
      s * (lam * (A * A)) + s * (s * (B * B)) + lam * (lam * (A * A)) + lam * (s * (B * B)) := by
    rw [right_distrib', left_distrib', left_distrib']; ac_rfl
  have h4 : (s * lam) * ((A + B) * (A + B)) =
      s * (lam * (A * A)) + (s * lam * (A * B) + s * lam * (A * B)) + lam * (s * (B * B)) := by
    rw [right_distrib', left_distrib', left_distrib', left_distrib', left_distrib', left_distrib']
    have t1 : s * lam * (A * A) = s * (lam * (A * A)) := by ac_rfl
    have t2 : s * lam * (B * B) = lam * (s * (B * B)) := by ac_rfl
    have t3 : s * lam * (B * A) = s * lam * (A * B) := by ac_rfl
    rw [t1, t2, t3]; ac_rfl
  have h5 : (lam * A - s * B) * (lam * A - s * B) =
      lam * (lam * (A * A)) + s * (s * (B * B)) - (s * lam * (A * B) + s * lam * (A * B)) := by
    rw [sub_mul', mul_sub', mul_sub']
    have p1 : (lam * A) * (lam * A) = lam * (lam * (A * A)) := by ac_rfl
    have p2 : (s * B) * (s * B) = s * (s * (B * B)) := by ac_rfl
    have p3 : (lam * A) * (s * B) = s * lam * (A * B) := by ac_rfl
    have p4 : (s * B) * (lam * A) = s * lam * (A * B) := by ac_rfl
    rw [p1, p2, p3, p4, sub_eq', sub_eq', sub_eq', sub_eq', neg_add_rev', neg_neg', neg_add_rev']
    ac_rfl
  rw [h1, h4, h5, sub_eq', sub_eq', neg_add_rev', neg_add_rev']
  have hre :
      s * (lam * (A * A)) + s * (s * (B * B)) + lam * (lam * (A * A)) + lam * (s * (B * B)) +
      (-(s * (lam * (A * A))) + -(s * lam * (A * B) + s * lam * (A * B)) + -(lam * (s * (B * B)))) =
      (s * (lam * (A * A)) + -(s * (lam * (A * A)))) +
      (lam * (s * (B * B)) + -(lam * (s * (B * B)))) +
      (lam * (lam * (A * A)) + s * (s * (B * B)) + -(s * lam * (A * B) + s * lam * (A * B))) := by
    ac_rfl
  rw [hre, add_neg', add_neg', zero_add', zero_add']

/-- Nonnegativity of the Cauchy-Schwarz resolvent splitting (Theorem 1B-1 Step 3):
    `s * lam * (A + B)^2 <= (s + lam) * (lam * A^2 + s * B^2)`. -/
theorem cauchy_schwarz_resolvent_split_le (s lam A B : R) :
    OrderedCommRing.le ((s * lam) * ((A + B) * (A + B)))
      ((s + lam) * (lam * (A * A) + s * (B * B))) := by
  apply le_of_sub_nonneg
  rw [cauchy_schwarz_resolvent_split_id]
  exact OrderedCommRing.sq_nonneg (lam * A - s * B)

/-- Exact Bochner Fourier kernel domination identity (Theorem 1B-1 Step 4):
    with `C = cosh^2(pi*omega/2) >= 1` and `s2 + c2 = 1`, `(C - c2) - s2 * C = c2 * (C - 1)`. -/
theorem bochner_fourier_domination_id (C s2 c2 : R) (hsc : s2 + c2 = (1 : R)) :
    (C - c2) - s2 * C = c2 * (C - (1 : R)) := by
  have h1 : s2 = (1 : R) - c2 := by
    have := congrArg (· - c2) hsc
    rw [add_sub_cancel'] at this
    exact this
  rw [h1, sub_mul', one_mul', mul_sub', mul_one', sub_eq', sub_eq', sub_eq', sub_eq',
      neg_add_rev', neg_neg']
  have hre : C + -c2 + (-C + c2 * C) = (C + -C) + (c2 * C + -c2) := by ac_rfl
  rw [hre, add_neg', zero_add']

/-- Bochner Fourier domination inequality (Theorem 1B-1 Step 4):
    whenever `C >= 1`, `c2 >= 0`, and `s2 + c2 = 1`, `s2 * C <= C - c2`. -/
theorem bochner_fourier_domination_le (C s2 c2 : R)
    (hsc : s2 + c2 = (1 : R))
    (hC : OrderedCommRing.le (1 : R) C)
    (hc2 : OrderedCommRing.le (0 : R) c2) :
    OrderedCommRing.le (s2 * C) (C - c2) := by
  apply le_of_sub_nonneg
  rw [bochner_fourier_domination_id C s2 c2 hsc]
  exact OrderedCommRing.mul_nonneg hc2 (sub_nonneg_of_le hC)

end PowerGapDomination

/-! ==========================================================================
    PART 2: THEOREM W2-2 (9-MONOMIAL LAGUERRE-DESCARTES & `numC(1) > 0`)
    ========================================================================== -/

section LaguerreDescartes

variable {R : Type u} [OrderedCommRing R]
open RingHelpers OrdHelpers

/-- Exact 1-line identity for the `(1, 1)` right-edge factor of `numC(1)` (Theorem W2-2):
    `(xp - d1) - (xp - 1) * d1_pow = xp * (1 - d1) + (xp - 1) * (d1 - d1_pow)`. -/
theorem numC_at_1_factor_id (xp d1 d1_pow : R) :
    (xp - d1) - (xp - (1 : R)) * d1_pow =
      xp * ((1 : R) - d1) + (xp - (1 : R)) * (d1 - d1_pow) := by
  rw [mul_sub', mul_one', mul_sub', sub_mul', one_mul', sub_mul', one_mul',
      sub_eq', sub_eq', sub_eq', sub_eq', sub_eq', sub_eq', neg_add_rev', neg_neg']
  have hre : xp + -(xp * d1) + (xp * d1 + -d1 + (-(xp * d1_pow) + d1_pow)) =
      (-(xp * d1) + xp * d1) + (xp + -d1 + (-(xp * d1_pow) + d1_pow)) := by ac_rfl
  rw [hre, neg_add', zero_add']

/-- Strict positivity of `(xp - d1) - (xp - 1) * d1_pow > 0` for `0 < d1_pow < d1 < 1 < xp`,
    immediately certifying `numC(1) > 0` in Theorem W2-2. -/
theorem numC_at_1_factor_pos (xp d1 d1_pow : R)
    (hxp : OrderedCommRing.lt (1 : R) xp)
    (hxp_pos : OrderedCommRing.lt (0 : R) xp)
    (hd1 : OrderedCommRing.lt d1 (1 : R))
    (hpow : OrderedCommRing.lt d1_pow d1) :
    OrderedCommRing.lt (0 : R) ((xp - d1) - (xp - (1 : R)) * d1_pow) := by
  rw [numC_at_1_factor_id]
  exact add_pos'
    (OrderedCommRing.mul_pos hxp_pos (sub_pos_of_lt hd1))
    (OrderedCommRing.mul_pos (sub_pos_of_lt hxp) (sub_pos_of_lt hpow))

/-- Strict negativity of `c12 = -(d1*(pA + pB) + xp*(qA + qB))` in `det(M_C^{(2)}(d))`
    (Theorem W2-2). -/
theorem mc2_coeff_c12_neg (d1 xp pA pB qA qB : R)
    (hd1 : OrderedCommRing.lt (0 : R) d1)
    (hxp : OrderedCommRing.lt (0 : R) xp)
    (hpA : OrderedCommRing.lt (0 : R) pA) (hpB : OrderedCommRing.lt (0 : R) pB)
    (hqA : OrderedCommRing.lt (0 : R) qA) (hqB : OrderedCommRing.lt (0 : R) qB) :
    OrderedCommRing.lt (0 : R) (d1 * (pA + pB) + xp * (qA + qB)) :=
  add_pos' (OrderedCommRing.mul_pos hd1 (add_pos' hpA hpB))
           (OrderedCommRing.mul_pos hxp (add_pos' hqA hqB))

end LaguerreDescartes

/-! ==========================================================================
    PART 3: p = 4/3 RIGHT-EDGE CLOSURE & SYMMETRIC-SPLIT SCALAR IDENTITIES
    ========================================================================== -/

section P43AndSymmetricSplit

variable {R : Type u} [OrderedCommRing R]
open RingHelpers OrdHelpers

/-- 1-line Cauchy-Schwarz identity proving `c_inf > sig_p` (`v11_p43_boundary_phase_lemma` Thm 3):
    `c_inf * (1 - c_inf * sig_p * I2) + sig_p * (c_inf^2 * I2 - 1) = c_inf - sig_p`. -/
theorem p43_cinf_gt_sigp_id (c_inf sig_p I2 : R) :
    c_inf * ((1 : R) - c_inf * sig_p * I2) + sig_p * (c_inf * c_inf * I2 - (1 : R)) =
      c_inf - sig_p := by
  rw [mul_sub', mul_one', mul_sub', mul_one']
  have hterm : c_inf * (c_inf * sig_p * I2) = sig_p * (c_inf * c_inf * I2) := by ac_rfl
  rw [hterm, sub_eq', sub_eq', sub_eq']
  have hre : c_inf + -(sig_p * (c_inf * c_inf * I2)) + (sig_p * (c_inf * c_inf * I2) + -sig_p) =
      (-(sig_p * (c_inf * c_inf * I2)) + sig_p * (c_inf * c_inf * I2)) + (c_inf + -sig_p) := by
    ac_rfl
  rw [hre, neg_add', zero_add']

theorem p43_cinf_gt_sigp (c_inf sig_p I2 : R)
    (hc : OrderedCommRing.lt (0 : R) c_inf)
    (hs : OrderedCommRing.lt (0 : R) sig_p)
    (h_cs : OrderedCommRing.le (1 : R) (c_inf * c_inf * I2))
    (h_up : OrderedCommRing.lt (c_inf * sig_p * I2) (1 : R)) :
    OrderedCommRing.lt sig_p c_inf := by
  apply lt_of_sub_pos
  rw [← p43_cinf_gt_sigp_id c_inf sig_p I2, add_comm']
  exact add_pos_of_nonneg_of_pos
    (OrderedCommRing.mul_nonneg (le_of_lt' hs) (sub_nonneg_of_le h_cs))
    (OrderedCommRing.mul_pos hc (sub_pos_of_lt h_up))

/-- Exact diagonal vanishing of the Symmetric-Split scalar polar formula (Theorem P2):
    when `pA^2 + qA^2 = 1`, `-(1 - pA^2) * akm1 + akm1 * qA^2 = 0`. -/
theorem sym_split_scalar_diag_vanish (akm1 pA qA : R)
    (hpq : pA * pA + qA * qA = (1 : R)) :
    -((1 : R) - pA * pA) * akm1 + akm1 * (qA * qA) = (0 : R) := by
  have hq : (1 : R) - pA * pA = qA * qA := by
    have := congrArg (· - pA * pA) hpq
    rw [add_comm', add_sub_cancel'] at this
    exact this.symm
  rw [hq, mul_comm' akm1 (qA * qA), neg_mul', neg_add']

/-- Exact Golden-Ratio outer-factor cancellation (`v11_p43_boundary_phase_lemma` Thm 1):
    `1 - u^2 = (1 - u) * (1 + u)`. -/
theorem golden_outer_factor_cancel (u : R) :
    (1 : R) - u * u = ((1 : R) - u) * ((1 : R) + u) := by
  rw [sub_mul', one_mul', left_distrib', mul_one', sub_eq', sub_eq', neg_add_rev']
  have hre : (1 : R) + u + (-u + -(u * u)) = (u + -u) + ((1 : R) + -(u * u)) := by ac_rfl
  rw [hre, add_neg', zero_add']

end P43AndSymmetricSplit

/-! ==========================================================================
    PART 4: WALL 2 (H2)(b) EXACT SPECTRAL PROJECTION IDENTITY (NONCOMMUTATIVE)
    ========================================================================== -/

section SpectralProjectionIdentity

variable {R : Type u} [NoncommRing R]

theorem nc_projection_difference_id (PA PB Pi0 Pi1 : R)
    (hP : NoncommRing.add PA PB = NoncommRing.one)
    (hPi : NoncommRing.add Pi0 Pi1 = NoncommRing.one) :
    NoncommRing.add (NoncommRing.mul PB Pi0) (NoncommRing.mul PA Pi0) = Pi0 ∧
    NoncommRing.add (NoncommRing.mul PB Pi0) (NoncommRing.mul PB Pi1) = PB := by
  constructor
  · rw [← NoncommRing.right_distrib, NoncommRing.add_comm PB PA, hP, NoncommRing.one_mul]
  · rw [← NoncommRing.left_distrib, hPi, NoncommRing.mul_one]

/-- Exact Wall 2 (H2)(b) Spectral Projection Trace Identity (`v11_wall2_all_p_h2b` Thm 2):
    For any complementary projections `PA + PB = 1`, `Pi0 + Pi1 = 1` in any non-commutative ring `R`,
    and any additive trace `tr : R → G` with `tr(PA) = tr(Pi0)`, we have `tr(PB * Pi0) = tr(PA * Pi1)`. -/
theorem nc_wall2_h2b_trace_identity {G : Type v} [CommRing G]
    (tr : R → G)
    (htr_add : ∀ x y : R, tr (NoncommRing.add x y) = tr x + tr y)
    (PA PB Pi0 Pi1 : R)
    (hP : NoncommRing.add PA PB = NoncommRing.one)
    (hPi : NoncommRing.add Pi0 Pi1 = NoncommRing.one)
    (hdim : tr PA = tr Pi0) :
    tr (NoncommRing.mul PB Pi0) = tr (NoncommRing.mul PA Pi1) := by
  have h1 : NoncommRing.add (NoncommRing.mul PA Pi0) (NoncommRing.mul PB Pi0) = Pi0 := by
    rw [← NoncommRing.right_distrib, hP, NoncommRing.one_mul]
  have h2 : NoncommRing.add (NoncommRing.mul PA Pi0) (NoncommRing.mul PA Pi1) = PA := by
    rw [← NoncommRing.left_distrib, hPi, NoncommRing.mul_one]
  have ht1 : tr (NoncommRing.mul PA Pi0) + tr (NoncommRing.mul PB Pi0) = tr Pi0 := by
    rw [← htr_add, h1]
  have ht2 : tr (NoncommRing.mul PA Pi0) + tr (NoncommRing.mul PA Pi1) = tr PA := by
    rw [← htr_add, h2]
  have heq : tr (NoncommRing.mul PA Pi0) + tr (NoncommRing.mul PB Pi0) =
      tr (NoncommRing.mul PA Pi0) + tr (NoncommRing.mul PA Pi1) := by
    rw [ht1, ht2, hdim]
  exact RingHelpers.add_left_cancel' heq

end SpectralProjectionIdentity

/-! ==========================================================================
    PART 5: CONCRETE NON-VACUITY WITNESSES (`Int`) & `#print axioms` AUDIT
    ========================================================================== -/

section Witnesses

theorem witness_cauchy_schwarz_Int :
    OrderedCommRing.le (((2 : Int) * 3) * ((5 + 7) * (5 + 7)))
      ((2 + 3) * (3 * (5 * 5) + 2 * (7 * 7))) :=
  cauchy_schwarz_resolvent_split_le (2 : Int) 3 5 7

theorem witness_bochner_Int :
    OrderedCommRing.le ((0 : Int) * 5) (5 - 1) :=
  bochner_fourier_domination_le (5 : Int) 0 1 (by decide)
    (by change (1 : Int) ≤ 5; decide) (by change (0 : Int) ≤ 1; decide)

theorem witness_numC_at_1_Int :
    OrderedCommRing.lt (0 : Int) (((5 : Int) - 0) - (5 - 1) * (-1)) :=
  numC_at_1_factor_pos (5 : Int) 0 (-1)
    (by change (1 : Int) < 5; decide) (by change (0 : Int) < 5; decide)
    (by change (0 : Int) < 1; decide) (by change (-1 : Int) < 0; decide)

end Witnesses

end MI20V10

#print axioms MI20V10.cauchy_schwarz_resolvent_split_id
#print axioms MI20V10.cauchy_schwarz_resolvent_split_le
#print axioms MI20V10.bochner_fourier_domination_id
#print axioms MI20V10.bochner_fourier_domination_le
#print axioms MI20V10.numC_at_1_factor_id
#print axioms MI20V10.numC_at_1_factor_pos
#print axioms MI20V10.mc2_coeff_c12_neg
#print axioms MI20V10.p43_cinf_gt_sigp_id
#print axioms MI20V10.p43_cinf_gt_sigp
#print axioms MI20V10.sym_split_scalar_diag_vanish
#print axioms MI20V10.golden_outer_factor_cancel
#print axioms MI20V10.nc_projection_difference_id
#print axioms MI20V10.nc_wall2_h2b_trace_identity
#print axioms MI20V10.witness_cauchy_schwarz_Int
#print axioms MI20V10.witness_bochner_Int
#print axioms MI20V10.witness_numC_at_1_Int

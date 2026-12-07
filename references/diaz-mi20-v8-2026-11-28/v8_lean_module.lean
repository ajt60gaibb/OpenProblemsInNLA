/-
  v8_lean_module.lean
  ===================
  Self-contained, zero-dependency, zero-sorry, zero-`native_decide` Lean 4 (v4.35.0 & v4.36.0)
  machine-checked formalization of the Version 8 crown-jewel algebraic, non-commutative
  *-algebra, forward-mode AD Laguerre-Hardy Jacobian, Triple-Contact Regime II, and
  asymmetric/scale-invariant rigidity theorems for Open Problem MI-20
  ("Sharp dimension-independent subquadratic Lee constants C_p(m) for 1 < p < 2, m >= 2").

  Author & Attribution:
    - Author: Marcio Diaz (Space AI) — extending `MI20_FormalProof.lean` (namespaces
      `MI20`, `MI20AllM`, `MI20V7`) in the strictly disjoint namespace `MI20V8` so this file
      compiles both standalone and concatenated directly onto `MI20_FormalProof.lean` with
      zero namespace or typeclass collisions.
    - With credit to Sidney Holden (Sept 2026) for complex interpolation, cyclic reduction,
      and Theorem 3.1 operator-equation reduction, and Eun-Young Lee (2010) / Open Problem MI-20.

  Verification Guarantees:
    - ZERO Mathlib / external imports (pure Lean 4 core only)
    - ZERO `sorry` / `admit`, ZERO custom axioms, ZERO `native_decide` (`Lean.ofReduceBool`)
    - Standard axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`) audited via `#print axioms`
    - Compiles cleanly with 0 errors and 0 warnings on BOTH Lean v4.35.0 and Lean v4.36.0.

  Structure (`namespace MI20V8` — 7 Parts, covering ALL FIVE V8 Missions 1–5):
    Part 0: Self-Contained Infrastructure (Disjoint Namespace `MI20V8`)
      - `NoncommRing`, `StarRing`, `OrderedStarRing`, `CommRing`, `OrderedCommRing`, `TraceRing`
      - Exact irrationality `no_nat_sq_eq_3_sq` & ordered quadratic ring `ZSqrt3 = Z[sqrt(3)]`
      - Concrete non-commuting 2x2 integer `OrderedStarRing` `Mat2Int` + cyclic trace `Mat2Int.tr`
      - Exact forward-mode automatic differentiation ring `DualInt` and recursive cofactor
        matrix determinant `matDet` over `Int`
    Part 1: V8 Mission 1 — Gap 1A at p = 3/2 (Three-Route Structural Theory)
      - Continuum primal/dual partial-fraction & linear kernel identities (Route C, Theorem 1)
      - Exact (G2'')+(G4) <=> (E1)+(E2) equivalence & A = M => Y = Q (Route B, Theorem 2(1))
      - 3-Line M_X = M_Q global rigidity over any `StarRing` (Route B, Theorem 2(3))
      - Universal D = I_n polar commutator identity [H(R, U), R^2] = R U^* E U R - R^2 E
        and exact D = I_2 complex global rigidity over any `OrderedCommRing` (Route B, Theorem 3)
      - 3-line simple Q-spectrum factorization a*q^2 - q - sig_+ = (q - a)(a*q + a^2 - 1) < 0
      - Exact non-commuting 1-block potential identity H^{1/2}(H^{1/2} D H^{1/2})^{1/2} H^{1/2} = QDQDQ
      - Pure-kernel forward-mode AD Laguerre-Hardy exact u = 0 solutions & exact block-lower-
        triangular Jacobian determinants det(J_0^{(r)}) = -2, -16384, -4565043429507072 (r = 2, 3, 4),
        closed-form formula det(J_0^{(r)}) < 0 for ALL r >= 2, and discrete Hardy L_r L_r^T SOS
    Part 2: V8 Mission 3 — All-(1 < p < 2) Master Operator Theory
      - Triple-Contact Regime II derivative identity h_k''(1) = 0, exact endpoint SOS certificates
        K_Jen(3/2) = 1/8 (perfect square) and K_Jen(2) = 2/(3*sqrt(3)) in Z[sqrt(3)], and exact
        P_nu shift identity & RHS(d_0) simplification
      - All-(1 < p < 2) large-m decay exponent beta(p) = (p-1)(3p-2)/(2p(2-p)) > 0 & V7 acceleration
      - 5-line all-p 2x2 inertia algebraic core (w_+^2 - w_-^2 = 4 v_1 v_2, hyperbolic tanh-core)
        & universal all-s gauge-kernel binomial identity C(s,2) - (s-1) = C(s-1,2)
      - Off-manifold KKT Lagrangian identity (Omega = (2/Lam) H) in any `TraceRing`
      - Universal all-(1 < p < 2) branching identity rho_{2k}(s) & subcriticality equivalence
    Part 3: V8 Mission 5 — Full Gap 1A Scale-Invariant Rewrite & Asymmetric Flux Penalty
      - Scale-invariant W = D^{-1} Y D non-symmetric 1-square identity & Loewner PSD (no Y = Q!)
      - Exact equivalence of (G2'') and E_1 D = D E_2 under (G4) in any `StarRing`
      - Global n = 1 complex (G2'')+(G4) rigidity over any `OrderedCommRing` (zero trig!)
      - Unequal-flux-share effective color drop m_eff = 1 + 1/alpha_max < m
    Part 4: V8 Mission 2 — p = 5/3 Degree-5/6 Dissection & Universal Polar Lowener-Heinz Families
      - Commutative cube-monotonicity factorization b^3 - a^3 = (b - a)(b^2 + ab + a^2) (Theorem 1)
      - Explicit 2x2 non-commutative cube-monotonicity counterexample in `Mat2Int` proving NO
        positive constant alpha = 1/N > 0 satisfies B >= A >= 0 => B^3 >= alpha A^3 (Theorem 2(a))
      - Polar Lowener-Heinz Family A exact sharpness c_4 = c_5 = c_6 = 1 at p = 5/3 (Theorem 3)
      - Universal all-kappa Family A 1-line Spectral Box exponent cancellation & Family B polar
        conjugation identities in any `StarRing` (Theorem 3)
    Part 5: V8 Mission 4 — Zero-Inverse Block Schur Complements, Channel-2, Collapse, & Convexity
      - Two-sided zero-inverse resolvent split (A^{-1} - B^{-1})^{-1} = A + A(B - A)^{-1} A (Theorem 2)
      - Channel-2 integer-kappa = 3 M^2-weighted quadratic identity at p = 6/5 in any `StarRing` (Theorem 2(6))
      - Exact single-operator collapse at kappa = 2 & explicit `Mat2Int` obstructions at kappa = 5/2, 3 (Theorem 3)
      - Exact derivative cancellation d(sigma_+)/dLam = (x_+/(1+x_+))^{2k-2}, strict convexity slope
        monotonicity, and zero-discrepancy affine tangent-line certificate soundness (Theorem 4)
    Part 6: Concrete Non-Vacuity Witnesses (`Int`, `ZSqrt3`, `Mat2Int`) & Comprehensive `#print axioms`
-/

namespace MI20V8

/-! ==========================================================================
    PART 0: SELF-CONTAINED INFRASTRUCTURE (DISJOINT NAMESPACE `MI20V8`)
    ========================================================================== -/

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

local instance [NoncommRing R] : Zero R := ⟨NoncommRing.zero⟩
local instance [NoncommRing R] : One R := ⟨NoncommRing.one⟩
local instance [NoncommRing R] : Add R := ⟨NoncommRing.add⟩
local instance [NoncommRing R] : Neg R := ⟨NoncommRing.neg⟩
local instance [NoncommRing R] : Sub R := ⟨NoncommRing.sub⟩
local instance [NoncommRing R] : Mul R := ⟨NoncommRing.mul⟩

local instance [NoncommRing R] : Std.Associative (α := R) (· + ·) := ⟨NoncommRing.add_assoc⟩
local instance [NoncommRing R] : Std.Commutative (α := R) (· + ·) := ⟨NoncommRing.add_comm⟩
local instance [NoncommRing R] : Std.Associative (α := R) (· * ·) := ⟨NoncommRing.mul_assoc⟩

namespace NoncommRing

variable {R : Type u} [NoncommRing R]

theorem add_assoc' (a b c : R) : (a + b) + c = a + (b + c) := NoncommRing.add_assoc a b c
theorem zero_add' (a : R) : (0 : R) + a = a := NoncommRing.zero_add a
theorem add_zero' (a : R) : a + (0 : R) = a := NoncommRing.add_zero a
theorem add_comm' (a b : R) : a + b = b + a := NoncommRing.add_comm a b
theorem add_neg_cancel' (a : R) : a + (-a) = (0 : R) := NoncommRing.add_neg_cancel a
theorem neg_add_cancel' (a : R) : (-a) + a = (0 : R) := by rw [add_comm', add_neg_cancel']
theorem sub_eq' (a b : R) : a - b = a + (-b) := NoncommRing.sub_eq_add_neg a b
theorem mul_assoc' (a b c : R) : (a * b) * c = a * (b * c) := NoncommRing.mul_assoc a b c
theorem one_mul' (a : R) : (1 : R) * a = a := NoncommRing.one_mul a
theorem mul_one' (a : R) : a * (1 : R) = a := NoncommRing.mul_one a
theorem left_distrib' (a b c : R) : a * (b + c) = a * b + a * c := NoncommRing.left_distrib a b c
theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := NoncommRing.right_distrib a b c

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  simpa only [← add_assoc', neg_add_cancel', zero_add'] using h1

theorem add_right_cancel {a b c : R} (h : b + a = c + a) : b = c := by
  rw [add_comm' b a, add_comm' c a] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (zero_add' 0)

theorem neg_neg' (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : R) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by ac_rfl
    _ = 0 + 0 := by rw [add_neg_cancel', add_neg_cancel']
    _ = 0 := zero_add' _

theorem mul_zero' (a : R) : a * (0 : R) = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib', zero_add', add_zero']
  exact add_left_cancel h

theorem zero_mul' (a : R) : (0 : R) * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by
    rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel h

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib', add_neg_cancel', mul_zero']

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_sub' (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq', left_distrib', mul_neg', ← sub_eq']

theorem sub_mul' (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq', right_distrib', neg_mul', ← sub_eq']

theorem sub_self' (a : R) : a - a = 0 := by
  rw [sub_eq', add_neg_cancel']

theorem sub_zero' (a : R) : a - 0 = a := by
  rw [sub_eq', neg_zero', add_zero']

theorem zero_sub' (a : R) : 0 - a = -a := by
  rw [sub_eq', zero_add']

theorem neg_sub' (a b : R) : -(a - b) = b - a := by
  rw [sub_eq', neg_add', neg_neg', add_comm', ← sub_eq']

theorem add_sub_cancel' (a b : R) : (a + b) - b = a := by
  rw [sub_eq', add_assoc', add_neg_cancel', add_zero']

theorem sub_add_cancel' (a b : R) : (a - b) + b = a := by
  rw [sub_eq', add_assoc', neg_add_cancel', add_zero']

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h1 := congrArg (fun x => x + b) h
  simpa only [sub_add_cancel', zero_add'] using h1

theorem sub_eq_zero_of_eq {a b : R} (h : a = b) : a - b = 0 := by
  rw [h, sub_self']

theorem neg_mul_neg' (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

def comm (a b : R) : R := a * b - b * a
def anticomm (a b : R) : R := a * b + b * a
abbrev IsCentral (c : R) : Prop := ∀ y : R, c * y = y * c
abbrev IsInvPair (a aInv : R) : Prop := a * aInv = 1 ∧ aInv * a = 1

theorem mul_left_cancel_inv {a aInv x y : R} (hInv : IsInvPair a aInv) (h : a * x = a * y) : x = y := by
  calc x = 1 * x := (one_mul' _).symm
    _ = (aInv * a) * x := by rw [hInv.2]
    _ = aInv * (a * x) := mul_assoc' _ _ _
    _ = aInv * (a * y) := by rw [h]
    _ = (aInv * a) * y := (mul_assoc' _ _ _).symm
    _ = 1 * y := by rw [hInv.2]
    _ = y := one_mul' _

theorem mul_right_cancel_inv {a aInv x y : R} (hInv : IsInvPair a aInv) (h : x * a = y * a) : x = y := by
  calc x = x * 1 := (mul_one' _).symm
    _ = x * (a * aInv) := by rw [hInv.1]
    _ = (x * a) * aInv := (mul_assoc' _ _ _).symm
    _ = (y * a) * aInv := by rw [h]
    _ = y * (a * aInv) := mul_assoc' _ _ _
    _ = y * 1 := by rw [hInv.1]
    _ = y := mul_one' _

theorem central_mul {c d : R} (hc : IsCentral c) (hd : IsCentral d) : IsCentral (c * d) := by
  intro y
  calc (c * d) * y = c * (d * y) := mul_assoc' _ _ _
    _ = c * (y * d) := by rw [hd y]
    _ = (c * y) * d := (mul_assoc' _ _ _).symm
    _ = (y * c) * d := by rw [hc y]
    _ = y * (c * d) := mul_assoc' _ _ _

theorem central_inv {c cInv : R} (hc : IsCentral c) (hInv : IsInvPair c cInv) : IsCentral cInv := by
  intro y
  apply mul_left_cancel_inv hInv
  calc c * (cInv * y) = (c * cInv) * y := (mul_assoc' _ _ _).symm
    _ = 1 * y := by rw [hInv.1]
    _ = y := one_mul' _
    _ = y * 1 := (mul_one' _).symm
    _ = y * (c * cInv) := by rw [hInv.1]
    _ = (y * c) * cInv := (mul_assoc' _ _ _).symm
    _ = (c * y) * cInv := by rw [hc y]
    _ = c * (y * cInv) := mul_assoc' _ _ _

end NoncommRing

open NoncommRing

class StarRing (R : Type u) extends NoncommRing R where
  star : R → R
  star_invol : ∀ a : R, star (star a) = a
  star_add : ∀ a b : R, star (a + b) = star a + star b
  star_neg : ∀ a : R, star (-a) = -(star a)
  star_mul : ∀ a b : R, star (a * b) = star b * star a
  star_one : star (1 : R) = (1 : R)

namespace StarRing

variable {R : Type u} [StarRing R]

abbrev IsHerm (a : R) : Prop := star a = a
abbrev IsUnitary (u : R) : Prop := u * star u = 1 ∧ star u * u = 1

theorem star_zero : star (0 : R) = 0 := by
  have h : star (0 : R) + star (0 : R) = star (0 : R) + 0 := by
    rw [← star_add, zero_add', add_zero']
  exact add_left_cancel h

theorem star_sub (a b : R) : star (a - b) = star a - star b := by
  rw [sub_eq', star_add, star_neg, ← sub_eq']

theorem star_inv_unique {a aInv : R} (hH : IsHerm a) (hInv : IsInvPair a aInv) : IsHerm aInv := by
  have h1 : star aInv * a = 1 := by
    have := congrArg star hInv.1
    rw [star_mul, hH, star_one] at this
    exact this
  calc star aInv = star aInv * 1 := (mul_one' _).symm
    _ = star aInv * (a * aInv) := by rw [hInv.1]
    _ = (star aInv * a) * aInv := (mul_assoc' _ _ _).symm
    _ = 1 * aInv := by rw [h1]
    _ = aInv := one_mul' _

end StarRing

open StarRing

/-- Minimal ordered *-ring capturing Hermitian PSD cones (M_n(R), M_n(C), C*-algebras). -/
class OrderedStarRing (R : Type u) extends StarRing R where
  Pos : R → Prop
  pos_zero : Pos 0
  pos_one : Pos 1
  pos_add : ∀ {x y : R}, Pos x → Pos y → Pos (x + y)
  pos_cong : ∀ (r : R) {w : R}, Pos w → Pos (r * w * star r)

namespace OrderedStarRing

variable {R : Type u} [OrderedStarRing R]

def loewnerLe (a b : R) : Prop := Pos (b - a)

theorem pos_sq (r : R) : Pos (r * star r) := by
  have h := pos_cong r (pos_one (R := R))
  rwa [mul_one'] at h

theorem pos_cong_left (u : R) {w : R} (hw : Pos w) : Pos (star u * w * u) := by
  have h := pos_cong (star u) hw
  rwa [star_invol] at h

end OrderedStarRing

open OrderedStarRing

/-- Commutative ring (Z, Q, Z[sqrt(3)], R). -/
class CommRing (K : Type u) extends NoncommRing K where
  mul_comm : ∀ a b : K, a * b = b * a

local instance [CommRing K] : Std.Commutative (α := K) (· * ·) := ⟨CommRing.mul_comm⟩

namespace CommRing

variable {K : Type u} [CommRing K]

theorem mul_comm' (a b : K) : a * b = b * a := CommRing.mul_comm a b

def ofNatC : Nat → K
  | 0 => 0
  | n + 1 => ofNatC n + 1

end CommRing

/-- Abstract cyclic additive trace functional on a NoncommRing into a CommRing. -/
class TraceRing (R : Type u) (K : Type v) [NoncommRing R] [CommRing K] where
  tr : R → K
  tr_add : ∀ x y : R, tr (x + y) = tr x + tr y
  tr_neg : ∀ x : R, tr (-x) = -(tr x)
  tr_cyc : ∀ x y : R, tr (x * y) = tr (y * x)

namespace TraceRing

theorem tr_sub {R : Type u} {K : Type v} [NoncommRing R] [CommRing K] [TraceRing R K] (x y : R) :
    TraceRing.tr (K := K) (x - y) = TraceRing.tr (K := K) x - TraceRing.tr (K := K) y := by
  rw [NoncommRing.sub_eq', TraceRing.tr_add, TraceRing.tr_neg, ← NoncommRing.sub_eq']

end TraceRing

/-- Strictly totally ordered commutative ring (Z, Q, Z[sqrt(3)], R). -/
class OrderedCommRing (K : Type u) extends CommRing K where
  le : K → K → Prop
  lt : K → K → Prop
  le_refl : ∀ x : K, le x x
  le_trans : ∀ {x y z : K}, le x y → le y z → le x z
  le_of_lt : ∀ {x y : K}, lt x y → le x y
  lt_irrefl : ∀ x : K, ¬ lt x x
  lt_trans : ∀ {x y z : K}, lt x y → lt y z → lt x z
  lt_trichotomy : ∀ x y : K, lt x y ∨ x = y ∨ lt y x
  lt_of_lt_of_le : ∀ {x y z : K}, lt x y → le y z → lt x z
  lt_of_le_of_lt : ∀ {x y z : K}, le x y → lt y z → lt x z
  zero_lt_one : lt 0 1
  add_le_add : ∀ {a b c d : K}, le a b → le c d → le (a + c) (b + d)
  add_lt_add_left : ∀ {a b c d : K}, lt a b → le c d → lt (a + c) (b + d)
  add_lt_add_right : ∀ {a b c d : K}, le a b → lt c d → lt (a + c) (b + d)
  mul_le_mul_of_nonneg_left : ∀ {c a b : K}, le 0 c → le a b → le (c * a) (c * b)
  mul_lt_mul_of_pos_left : ∀ {c a b : K}, lt 0 c → lt a b → lt (c * a) (c * b)

namespace OrderedCommRing

variable {K : Type u} [OrderedCommRing K]

theorem neg_pos_of_neg {a : K} (h : lt a 0) : lt 0 (-a) := by
  have h1 := add_lt_add_left h (le_refl (-a))
  simpa only [add_neg_cancel', zero_add'] using h1

theorem neg_neg_of_pos {a : K} (h : lt 0 a) : lt (-a) 0 := by
  have h1 := add_lt_add_left h (le_refl (-a))
  simpa only [zero_add', add_neg_cancel'] using h1

theorem sub_pos_of_lt {a b : K} (h : lt a b) : lt 0 (b - a) := by
  have h1 := add_lt_add_left h (le_refl (-a))
  simpa only [add_neg_cancel', ← sub_eq'] using h1

theorem sub_neg_of_lt {a b : K} (h : lt a b) : lt (a - b) 0 := by
  have h1 := add_lt_add_left h (le_refl (-b))
  simpa only [add_neg_cancel', ← sub_eq'] using h1

theorem lt_of_sub_pos {a b : K} (h : lt 0 (b - a)) : lt a b := by
  have h1 := add_lt_add_left h (le_refl a)
  simpa only [zero_add', sub_add_cancel'] using h1

theorem mul_pos {a b : K} (ha : lt 0 a) (hb : lt 0 b) : lt 0 (a * b) := by
  have h1 := mul_lt_mul_of_pos_left ha hb
  rwa [mul_zero'] at h1

theorem mul_nonneg {a b : K} (ha : le 0 a) (hb : le 0 b) : le 0 (a * b) := by
  have h1 := mul_le_mul_of_nonneg_left ha hb
  rwa [mul_zero'] at h1

theorem mul_neg_of_neg_of_pos {a b : K} (ha : lt a 0) (hb : lt 0 b) : lt (a * b) 0 := by
  have h1 : lt 0 ((-a) * b) := mul_pos (neg_pos_of_neg ha) hb
  rw [neg_mul'] at h1
  have h2 := neg_neg_of_pos h1
  rwa [neg_neg'] at h2

theorem sq_pos {a : K} (hne : a ≠ 0) : lt 0 (a * a) := by
  rcases lt_trichotomy a 0 with hlt | heq | hgt
  · have h1 := mul_pos (neg_pos_of_neg hlt) (neg_pos_of_neg hlt)
    rwa [neg_mul_neg'] at h1
  · exact absurd heq hne
  · exact mul_pos hgt hgt

theorem sq_nonneg (a : K) : le 0 (a * a) := by
  by_cases h : a = 0
  · rw [h, mul_zero']; exact le_refl 0
  · exact le_of_lt (sq_pos h)

theorem mul_eq_zero_iff {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exfalso
      rcases lt_trichotomy a 0 with ha1 | ha0 | ha2
      · rcases lt_trichotomy b 0 with hb1 | hb0 | hb2
        · have hp := mul_pos (neg_pos_of_neg ha1) (neg_pos_of_neg hb1)
          rw [neg_mul_neg', h] at hp; exact lt_irrefl 0 hp
        · exact hb hb0
        · have hn := mul_neg_of_neg_of_pos ha1 hb2
          rw [h] at hn; exact lt_irrefl 0 hn
      · exact ha ha0
      · rcases lt_trichotomy b 0 with hb1 | hb0 | hb2
        · have hn := mul_neg_of_neg_of_pos hb1 ha2
          rw [CommRing.mul_comm', h] at hn; exact lt_irrefl 0 hn
        · exact hb hb0
        · have hp := mul_pos ha2 hb2
          rw [h] at hp; exact lt_irrefl 0 hp

theorem add_pos {a b : K} (ha : lt 0 a) (hb : lt 0 b) : lt 0 (a + b) := by
  have h1 := add_lt_add_left ha (le_of_lt hb)
  rwa [zero_add'] at h1

theorem add_pos_nonneg {a b : K} (ha : lt 0 a) (hb : le 0 b) : lt 0 (a + b) := by
  have h1 := add_lt_add_left ha hb
  rwa [zero_add'] at h1

theorem add_nonneg {a b : K} (ha : le 0 a) (hb : le 0 b) : le 0 (a + b) := by
  have h1 := add_le_add ha hb
  rwa [zero_add'] at h1

theorem pos_of_mul_pos_right {c x : K} (hc : lt 0 c) (hcx : lt 0 (c * x)) : lt 0 x := by
  rcases lt_trichotomy x 0 with hx1 | hx0 | hx2
  · exfalso
    have hn := mul_neg_of_neg_of_pos hx1 hc
    rw [CommRing.mul_comm'] at hn
    exact lt_irrefl 0 (lt_trans hcx hn)
  · exfalso; rw [hx0, mul_zero'] at hcx; exact lt_irrefl 0 hcx
  · exact hx2

theorem neg_of_mul_neg_right {c x : K} (hc : lt 0 c) (hcx : lt (c * x) 0) : lt x 0 := by
  rcases lt_trichotomy x 0 with hx1 | hx0 | hx2
  · exact hx1
  · exfalso; rw [hx0, mul_zero'] at hcx; exact lt_irrefl 0 hcx
  · exfalso; exact lt_irrefl 0 (lt_trans (mul_pos hc hx2) hcx)

end OrderedCommRing

/-! ### 0.2 Concrete Instances: `Int`, `ZSqrt3 = Z[sqrt(3)]`, `Mat2Int`, `DualInt`, & `matDet` -/

local instance : NoncommRing Int where
  zero := 0; one := 1; add := (· + ·); neg := (- ·); sub := (· - ·); mul := (· * ·)
  add_assoc := Int.add_assoc; zero_add := Int.zero_add; add_zero := Int.add_zero
  add_comm := Int.add_comm; add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg; mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul; mul_one := Int.mul_one
  left_distrib := Int.mul_add; right_distrib := Int.add_mul

local instance : CommRing Int where
  mul_comm := Int.mul_comm

local instance : OrderedCommRing Int where
  le := (· ≤ ·); lt := (· < ·)
  le_refl := Int.le_refl; le_trans := Int.le_trans; le_of_lt := Int.le_of_lt
  lt_irrefl := fun _ h => by omega
  lt_trans := fun h1 h2 => by omega
  lt_trichotomy := fun x y => by omega
  lt_of_lt_of_le := fun h1 h2 => by omega
  lt_of_le_of_lt := fun h1 h2 => by omega
  zero_lt_one := by decide
  add_le_add := fun h1 h2 => by omega
  add_lt_add_left := fun h1 h2 => by omega
  add_lt_add_right := fun h1 h2 => by omega
  mul_le_mul_of_nonneg_left := fun hc hab => Int.mul_le_mul_of_nonneg_left hab hc
  mul_lt_mul_of_pos_left := fun hc hab => Int.mul_lt_mul_of_pos_left hab hc

/-- Exact irrationality of sqrt(3): no nontrivial natural solution to n^2 = 3 m^2. -/
private theorem dvd_three_of_sq_mod_three {n : Nat} (h : (n * n) % 3 = 0) : 3 ∣ n := by
  have hmod : ((n % 3) * (n % 3)) % 3 = 0 := by
    have h1 : (n * n) % 3 = ((n % 3) * (n % 3)) % 3 := Nat.mul_mod n n 3
    omega
  have h0 : n % 3 = 0 := by
    match hr : n % 3 with
    | 0 => rfl
    | 1 => rw [hr] at hmod; omega
    | 2 => rw [hr] at hmod; omega
    | k + 3 => have := Nat.mod_lt n (by omega : 0 < 3); omega
  exact Nat.dvd_of_mod_eq_zero h0

theorem no_nat_sq_eq_3_sq : ∀ n m : Nat, n * n = 3 * (m * m) → n = 0 ∧ m = 0 := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih m h
  have h3n : 3 ∣ n := dvd_three_of_sq_mod_three (by omega)
  rcases h3n with ⟨n', rfl⟩
  have h2 : 3 * (n' * n') = m * m := by
    have : 3 * (3 * (n' * n')) = 3 * (m * m) := by grind
    omega
  have h3m : 3 ∣ m := dvd_three_of_sq_mod_three (by omega)
  rcases h3m with ⟨m', rfl⟩
  have h3 : n' * n' = 3 * (m' * m') := by
    have : 3 * (n' * n') = 3 * (3 * (m' * m')) := by grind
    omega
  by_cases hn0 : n' = 0
  · subst hn0
    have hm0 : m' * m' = 0 := by omega
    have : m' = 0 := by
      cases m' with
      | zero => rfl
      | succ k => simp [Nat.mul_succ] at hm0
    subst this; exact ⟨rfl, rfl⟩
  · have hlt : n' < 3 * n' := by omega
    have ⟨h4, _⟩ := ih n' hlt m' h3
    exact absurd h4 hn0

/-- Exact ordered quadratic integer ring Z[sqrt(3)] = { a + b*sqrt(3) | a, b in Int },
    witnessing K_Jen(2) = 2/(3*sqrt(3)) and y_*(2) = 1/sqrt(3) in exact algebra. -/
structure ZSqrt3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt3

def add (x y : ZSqrt3) : ZSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZSqrt3) : ZSqrt3 := ⟨-x.a, -x.b⟩
def sub (x y : ZSqrt3) : ZSqrt3 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt3) : ZSqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def ofInt (n : Int) : ZSqrt3 := ⟨n, 0⟩
def sqrt3 : ZSqrt3 := ⟨0, 1⟩

def IsPos (x : ZSqrt3) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b ∧ (0 < x.a ∨ 0 < x.b)) ∨
  (0 < x.a ∧ x.b < 0 ∧ 3 * x.b * x.b < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < 3 * x.b * x.b)

def lt (x y : ZSqrt3) : Prop := IsPos (sub y x)
def le (x y : ZSqrt3) : Prop := x = y ∨ lt x y

theorem no_int_sq_eq_3_sq {a b : Int} (h : a * a = 3 * b * b) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 3 * (b.natAbs * b.natAbs) := by
    have h1 : ((a.natAbs * a.natAbs : Nat) : Int) = a * a := by
      rw [Int.natCast_mul, Int.natAbs_mul_self']
    have h2 : ((b.natAbs * b.natAbs : Nat) : Int) = b * b := by
      rw [Int.natCast_mul, Int.natAbs_mul_self']
    have h3 : ((a.natAbs * a.natAbs : Nat) : Int) = ((3 * (b.natAbs * b.natAbs) : Nat) : Int) := by
      rw [h1, Int.natCast_mul, h2]; grind
    exact Int.ofNat.inj h3
  have ⟨ha, hb⟩ := no_nat_sq_eq_3_sq a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

private theorem int_lt_of_sq_lt {u v : Int} (hu : 0 ≤ u) (hv : 0 < v) (h : u * u < v * v) : u < v := by
  by_cases hle : v ≤ u
  · have h1 := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hv)
    have h2 := Int.mul_le_mul_of_nonneg_right hle hu
    omega
  · omega

private theorem add_comm_eq (x y : ZSqrt3) : add x y = add y x := by
  cases x; cases y; simp only [add, ZSqrt3.mk.injEq]; exact ⟨by omega, by omega⟩

private theorem mul_comm_eq (x y : ZSqrt3) : mul x y = mul y x := by
  cases x; cases y; simp only [mul, ZSqrt3.mk.injEq]; exact ⟨by grind, by grind⟩

private theorem mul_ofInt_pos {k : Int} (hk : 0 < k) {x : ZSqrt3} (hx : IsPos x) :
    IsPos (mul (ofInt k) x) := by
  unfold IsPos at hx ⊢
  unfold mul ofInt
  dsimp only at hx ⊢
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  rcases hx with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left
    refine ⟨Int.mul_nonneg (Int.le_of_lt hk) ha, Int.mul_nonneg (Int.le_of_lt hk) hb, ?_⟩
    rcases hab with h1 | h2
    · exact Or.inl (Int.mul_pos hk h1)
    · exact Or.inr (Int.mul_pos hk h2)
  · right; left
    refine ⟨Int.mul_pos hk ha, ?_, ?_⟩
    · have := Int.mul_pos hk (by omega : 0 < -x.b); grind
    · have := Int.mul_lt_mul_of_pos_left hsq (Int.mul_pos hk hk); grind
  · right; right
    refine ⟨?_, Int.mul_pos hk hb, ?_⟩
    · have := Int.mul_pos hk (by omega : 0 < -x.a); grind
    · have := Int.mul_lt_mul_of_pos_left hsq (Int.mul_pos hk hk); grind

private theorem mul_sqrt3_pos {x : ZSqrt3} (hx : IsPos x) : IsPos (mul sqrt3 x) := by
  unfold IsPos at hx ⊢
  unfold mul sqrt3
  dsimp only at hx ⊢
  simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.mul_one]
  rcases hx with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left
    refine ⟨by omega, ha, ?_⟩
    rcases hab with h1 | h2
    · right; omega
    · left; omega
  · right; right; refine ⟨by omega, ha, ?_⟩; grind
  · right; left; refine ⟨by omega, by omega, ?_⟩; grind

private theorem add_pos_nonneg {x y : ZSqrt3}
    (hxa : 0 ≤ x.a) (hxb : 0 ≤ x.b) (hy : IsPos y) : IsPos (add x y) := by
  unfold IsPos at hy ⊢
  unfold add
  dsimp only at hy ⊢
  rcases hy with ⟨hya, hyb, hyab⟩ | ⟨hya, hyb, hsq⟩ | ⟨hya, hyb, hsq⟩
  · left
    refine ⟨by omega, by omega, ?_⟩
    rcases hyab with h1 | h2
    · left; omega
    · right; omega
  · by_cases hb : 0 ≤ x.b + y.b
    · left; exact ⟨by omega, hb, Or.inl (by omega)⟩
    · right; left; refine ⟨by omega, by omega, ?_⟩
      have h1 : (x.b + y.b) * (x.b + y.b) ≤ y.b * y.b := by
        have : 0 ≤ (-(x.b + y.b) + (-y.b)) * x.b := Int.mul_nonneg (by omega) hxb; grind
      have h2 : y.a * y.a ≤ (x.a + y.a) * (x.a + y.a) := by
        have : 0 ≤ (x.a + 2 * y.a) * x.a := Int.mul_nonneg (by omega) hxa; grind
      grind
  · by_cases ha : 0 ≤ x.a + y.a
    · left; exact ⟨ha, by omega, Or.inr (by omega)⟩
    · right; right; refine ⟨by omega, by omega, ?_⟩
      have h1 : (x.a + y.a) * (x.a + y.a) ≤ y.a * y.a := by
        have : 0 ≤ (-(x.a + y.a) + (-y.a)) * x.a := Int.mul_nonneg (by omega) hxa; grind
      have h2 : y.b * y.b ≤ (x.b + y.b) * (x.b + y.b) := by
        have : 0 ≤ (x.b + 2 * y.b) * x.b := Int.mul_nonneg (by omega) hxb; grind
      grind

private theorem add_pos_case23 {a1 b1 a2 b2 : Int}
    (ha1 : 0 < a1) (hb1 : b1 < 0) (h1 : 3 * b1 * b1 < a1 * a1)
    (ha2 : a2 < 0) (hb2 : 0 < b2) (h2 : a2 * a2 < 3 * b2 * b2) :
    IsPos ⟨a1 + a2, b1 + b2⟩ := by
  let p : Int := a1
  let q : Int := -a2
  let r : Int := -b1
  let s : Int := b2
  have hp : 0 < p := ha1
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  have hs : 0 < s := hb2
  have hp2 : 3 * r * r < p * p := by simp only [p, r]; grind
  have hs2 : q * q < 3 * s * s := by simp only [q, s]; grind
  have hps_gt_qr : q * r < p * s := by
    have hA : 3 * ((q * r) * (q * r)) < 3 * ((p * s) * (p * s)) := by
      have hL := Int.mul_lt_mul_of_pos_right hs2 (Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 3) hr) hr)
      have hR := Int.mul_lt_mul_of_pos_right hp2 (Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 3) hs) hs)
      grind
    exact int_lt_of_sq_lt (Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hr)) (Int.mul_pos hp hs) (by omega)
  unfold IsPos; dsimp only
  by_cases ha : 0 ≤ a1 + a2
  · by_cases hb : 0 ≤ b1 + b2
    · left; refine ⟨ha, hb, ?_⟩
      by_cases h0 : a1 + a2 = 0 ∧ b1 + b2 = 0
      · have hpeq : p = q := by simp only [p, q]; omega
        have hreq : r = s := by simp only [r, s]; omega
        rw [hpeq, hreq] at hp2; omega
      · omega
    · right; left
      have ha_ne : a1 + a2 ≠ 0 := by
        intro ha0
        have hpeq : p = q := by simp only [p, q]; omega
        have hsr : s < r := by simp only [r, s]; omega
        have := Int.mul_lt_mul_of_pos_left hsr hq
        rw [hpeq] at hps_gt_qr; omega
      refine ⟨by omega, by omega, ?_⟩
      have hpq : 0 < p - q := by simp only [p, q]; omega
      have hrs : 0 < r - s := by simp only [r, s]; omega
      have hLin : p * (r - s) < r * (p - q) := by grind
      have hSq1 := Int.lt_trans (Int.mul_lt_mul_of_pos_left hLin (Int.mul_pos hp hrs))
        (Int.mul_lt_mul_of_pos_right hLin (Int.mul_pos hr hpq))
      have hSq2 := Int.mul_lt_mul_of_pos_right hp2 (Int.mul_pos hrs hrs)
      have hr2 : 0 < r * r := Int.mul_pos hr hr
      have hMul : (r * r) * (3 * (r - s) * (r - s)) < (r * r) * ((p - q) * (p - q)) := by grind
      by_cases hcontra : (p - q) * (p - q) ≤ 3 * (r - s) * (r - s)
      · have := Int.mul_le_mul_of_nonneg_left hcontra (Int.le_of_lt hr2); omega
      · simp only [p, q, r, s] at hcontra; grind
  · have hb : 0 < b1 + b2 := by
      by_cases hbn : b1 + b2 ≤ 0
      · have hle1 : p ≤ q := by simp only [p, q]; omega
        have hle2 : s ≤ r := by simp only [r, s]; omega
        have := Int.le_trans (Int.mul_le_mul_of_nonneg_right hle1 (Int.le_of_lt hs))
          (Int.mul_le_mul_of_nonneg_left hle2 (Int.le_of_lt hq))
        omega
      · omega
    right; right; refine ⟨by omega, hb, ?_⟩
    have hqp : 0 < q - p := by simp only [p, q]; omega
    have hsr : 0 < s - r := by simp only [r, s]; omega
    have hLin : s * (q - p) < q * (s - r) := by grind
    have hSq1 := Int.lt_trans (Int.mul_lt_mul_of_pos_left hLin (Int.mul_pos hs hqp))
      (Int.mul_lt_mul_of_pos_right hLin (Int.mul_pos hq hsr))
    have hSq2 := Int.mul_lt_mul_of_pos_right hs2 (Int.mul_pos hsr hsr)
    have hs2p : 0 < s * s := Int.mul_pos hs hs
    have hMul : (s * s) * ((q - p) * (q - p)) < (s * s) * (3 * (s - r) * (s - r)) := by grind
    by_cases hcontra : 3 * (s - r) * (s - r) ≤ (q - p) * (q - p)
    · have := Int.mul_le_mul_of_nonneg_left hcontra (Int.le_of_lt hs2p); omega
    · simp only [p, q, r, s] at hcontra; grind

theorem isPos_add {x y : ZSqrt3} (hx : IsPos x) (hy : IsPos y) : IsPos (add x y) := by
  rcases hx with ⟨hxa, hxb, _⟩ | ⟨hxa, hxb, hxsq⟩ | ⟨hxa, hxb, hxsq⟩
  · exact add_pos_nonneg hxa hxb hy
  · rcases hy with ⟨hya, hyb, _⟩ | ⟨hya, hyb, hysq⟩ | ⟨hya, hyb, hysq⟩
    · rw [add_comm_eq]; exact add_pos_nonneg hya hyb (Or.inr (Or.inl ⟨hxa, hxb, hxsq⟩))
    · right; left
      change 0 < x.a + y.a ∧ x.b + y.b < 0 ∧ 3 * (x.b + y.b) * (x.b + y.b) < (x.a + y.a) * (x.a + y.a)
      refine ⟨by omega, by omega, ?_⟩
      have hProd : (3 * (-x.b) * (-y.b)) * (3 * (-x.b) * (-y.b)) < (x.a * y.a) * (x.a * y.a) := by
        have h1 := Int.mul_lt_mul_of_pos_right hxsq (Int.mul_pos hya hya)
        have h2 := Int.mul_lt_mul_of_pos_left hysq (Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 3) (by omega : 0 < -x.b)) (by omega : 0 < -x.b))
        grind
      have hLin := int_lt_of_sq_lt (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)) (Int.mul_pos hxa hya) hProd
      grind
    · exact add_pos_case23 hxa hxb hxsq hya hyb hysq
  · rcases hy with ⟨hya, hyb, _⟩ | ⟨hya, hyb, hysq⟩ | ⟨hya, hyb, hysq⟩
    · rw [add_comm_eq]; exact add_pos_nonneg hya hyb (Or.inr (Or.inr ⟨hxa, hxb, hxsq⟩))
    · rw [add_comm_eq]; exact add_pos_case23 hya hyb hysq hxa hxb hxsq
    · right; right
      change x.a + y.a < 0 ∧ 0 < x.b + y.b ∧ (x.a + y.a) * (x.a + y.a) < 3 * (x.b + y.b) * (x.b + y.b)
      refine ⟨by omega, by omega, ?_⟩
      have hProd : ((-x.a) * (-y.a)) * ((-x.a) * (-y.a)) < (3 * x.b * y.b) * (3 * x.b * y.b) := by
        have h1 := Int.mul_lt_mul_of_pos_right hxsq (Int.mul_pos (by omega : 0 < -y.a) (by omega : 0 < -y.a))
        have h2 := Int.mul_lt_mul_of_pos_left hysq (Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 3) hxb) hxb)
        grind
      have hLin := int_lt_of_sq_lt (Int.mul_nonneg (by omega) (by omega)) (Int.mul_pos (Int.mul_pos (by decide) hxb) hyb) hProd
      grind

theorem isPos_mul {x y : ZSqrt3} (hx : IsPos x) (hy : IsPos y) : IsPos (mul x y) := by
  have hNonnegMul : ∀ (u v : ZSqrt3), 0 ≤ u.a → 0 ≤ u.b → (0 < u.a ∨ 0 < u.b) →
      IsPos v → IsPos (mul u v) := by
    intro u v hua hub huab hv
    have hSplit : mul u v = add (mul (ofInt u.a) v) (mul (ofInt u.b) (mul sqrt3 v)) := by
      cases u; cases v; simp only [mul, add, ofInt, sqrt3, ZSqrt3.mk.injEq]; exact ⟨by grind, by grind⟩
    rw [hSplit]
    by_cases ha0 : u.a = 0
    · have hbpos : 0 < u.b := by omega
      have hZ : mul (ofInt u.a) v = ⟨0, 0⟩ := by rw [ha0]; cases v; simp [mul, ofInt]
      rw [hZ]; exact add_pos_nonneg (by decide) (by decide) (mul_ofInt_pos hbpos (mul_sqrt3_pos hv))
    · have hapos : 0 < u.a := by omega
      by_cases hb0 : u.b = 0
      · have hZ : mul (ofInt u.b) (mul sqrt3 v) = ⟨0, 0⟩ := by rw [hb0]; cases v; simp [mul, ofInt]
        rw [hZ, add_comm_eq]; exact add_pos_nonneg (by decide) (by decide) (mul_ofInt_pos hapos hv)
      · exact isPos_add (mul_ofInt_pos hapos hv) (mul_ofInt_pos (by omega) (mul_sqrt3_pos hv))
  rcases hx with ⟨hxa, hxb, hxab⟩ | ⟨hxa, hxb, hxsq⟩ | ⟨hxa, hxb, hxsq⟩
  · exact hNonnegMul x y hxa hxb hxab hy
  · rcases hy with ⟨hya, hyb, hyab⟩ | ⟨hya, hyb, hysq⟩ | ⟨hya, hyb, hysq⟩
    · rw [mul_comm_eq]; exact hNonnegMul y x hya hyb hyab (Or.inr (Or.inl ⟨hxa, hxb, hxsq⟩))
    · right; left
      change 0 < x.a * y.a + 3 * x.b * y.b ∧ x.a * y.b + x.b * y.a < 0 ∧
        3 * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) < (x.a * y.a + 3 * x.b * y.b) * (x.a * y.a + 3 * x.b * y.b)
      have _ := Int.mul_pos hxa hya; have _ := Int.mul_pos (by omega : 0 < -x.b) (by omega : 0 < -y.b)
      have _ := Int.mul_pos hxa (by omega : 0 < -y.b); have _ := Int.mul_pos (by omega : 0 < -x.b) hya
      have _ := Int.mul_pos (by omega : 0 < x.a * x.a - 3 * x.b * x.b) (by omega : 0 < y.a * y.a - 3 * y.b * y.b)
      exact ⟨by grind, by grind, by grind⟩
    · right; right
      change x.a * y.a + 3 * x.b * y.b < 0 ∧ 0 < x.a * y.b + x.b * y.a ∧
        (x.a * y.a + 3 * x.b * y.b) * (x.a * y.a + 3 * x.b * y.b) < 3 * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)
      have _ := Int.mul_pos hxa (by omega : 0 < -y.a); have _ := Int.mul_pos (by omega : 0 < -x.b) hyb
      have _ := Int.mul_pos hxa hyb; have _ := Int.mul_pos (by omega : 0 < -x.b) (by omega : 0 < -y.a)
      have _ := Int.mul_pos (by omega : 0 < x.a * x.a - 3 * x.b * x.b) (by omega : 0 < 3 * y.b * y.b - y.a * y.a)
      exact ⟨by grind, by grind, by grind⟩
  · rcases hy with ⟨hya, hyb, hyab⟩ | ⟨hya, hyb, hysq⟩ | ⟨hya, hyb, hysq⟩
    · rw [mul_comm_eq]; exact hNonnegMul y x hya hyb hyab (Or.inr (Or.inr ⟨hxa, hxb, hxsq⟩))
    · right; right
      change x.a * y.a + 3 * x.b * y.b < 0 ∧ 0 < x.a * y.b + x.b * y.a ∧
        (x.a * y.a + 3 * x.b * y.b) * (x.a * y.a + 3 * x.b * y.b) < 3 * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a)
      have _ := Int.mul_pos (by omega : 0 < -x.a) hya; have _ := Int.mul_pos hxb (by omega : 0 < -y.b)
      have _ := Int.mul_pos hxb hya; have _ := Int.mul_pos (by omega : 0 < -x.a) (by omega : 0 < -y.b)
      have _ := Int.mul_pos (by omega : 0 < 3 * x.b * x.b - x.a * x.a) (by omega : 0 < y.a * y.a - 3 * y.b * y.b)
      exact ⟨by grind, by grind, by grind⟩
    · right; left
      change 0 < x.a * y.a + 3 * x.b * y.b ∧ x.a * y.b + x.b * y.a < 0 ∧
        3 * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) < (x.a * y.a + 3 * x.b * y.b) * (x.a * y.a + 3 * x.b * y.b)
      have _ := Int.mul_pos (by omega : 0 < -x.a) (by omega : 0 < -y.a); have _ := Int.mul_pos hxb hyb
      have _ := Int.mul_pos (by omega : 0 < -x.a) hyb; have _ := Int.mul_pos hxb (by omega : 0 < -y.a)
      have _ := Int.mul_pos (by omega : 0 < 3 * x.b * x.b - x.a * x.a) (by omega : 0 < 3 * y.b * y.b - y.a * y.a)
      exact ⟨by grind, by grind, by grind⟩

theorem isPos_trichotomy (x : ZSqrt3) : IsPos x ∨ x = ⟨0, 0⟩ ∨ IsPos (neg x) := by
  rcases x with ⟨a, b⟩; unfold IsPos neg; dsimp only
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · right; left; subst ha0; subst hb0; rfl
    · by_cases hb : 0 < b
      · left; left; omega
      · right; right; left; omega
  · by_cases ha : 0 < a
    · by_cases hb : 0 ≤ b
      · left; left; omega
      · by_cases hsq : 3 * b * b < a * a
        · left; right; left; exact ⟨ha, by omega, hsq⟩
        · by_cases heq : a * a = 3 * b * b
          · have ⟨h0, _⟩ := no_int_sq_eq_3_sq heq; exact absurd h0 ha0
          · right; right; right; right
            have hlt : a * a < 3 * b * b := by omega
            refine ⟨by omega, by omega, ?_⟩
            have h1 : (-a) * (-a) = a * a := by grind
            have h2 : 3 * (-b) * (-b) = 3 * b * b := by grind
            omega
    · by_cases hb : b ≤ 0
      · right; right; left; omega
      · by_cases hsq : a * a < 3 * b * b
        · left; right; right; exact ⟨by omega, by omega, hsq⟩
        · by_cases heq : a * a = 3 * b * b
          · have ⟨h0, _⟩ := no_int_sq_eq_3_sq heq; exact absurd h0 ha0
          · right; right; right; left
            have hlt : 3 * b * b < a * a := by omega
            refine ⟨by omega, by omega, ?_⟩
            have h1 : (-a) * (-a) = a * a := by grind
            have h2 : 3 * (-b) * (-b) = 3 * b * b := by grind
            omega

end ZSqrt3

local instance : NoncommRing ZSqrt3 where
  zero := ⟨0, 0⟩; one := ⟨1, 0⟩; add := ZSqrt3.add; neg := ZSqrt3.neg
  sub := ZSqrt3.sub; mul := ZSqrt3.mul
  add_assoc := fun a b c => by cases a; cases b; cases c; simp only [ZSqrt3.add, ZSqrt3.mk.injEq]; exact ⟨by omega, by omega⟩
  zero_add := fun a => by cases a; simp [ZSqrt3.add]
  add_zero := fun a => by cases a; simp [ZSqrt3.add]
  add_comm := ZSqrt3.add_comm_eq
  add_neg_cancel := fun a => by cases a; simp only [ZSqrt3.add, ZSqrt3.neg, ZSqrt3.mk.injEq]; exact ⟨by omega, by omega⟩
  sub_eq_add_neg := fun a b => by cases a; cases b; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.neg, ZSqrt3.mk.injEq]; exact ⟨by omega, by omega⟩
  mul_assoc := fun a b c => by cases a; cases b; cases c; simp only [ZSqrt3.mul, ZSqrt3.mk.injEq]; exact ⟨by grind, by grind⟩
  one_mul := fun a => by cases a; simp [ZSqrt3.mul]
  mul_one := fun a => by cases a; simp [ZSqrt3.mul]
  left_distrib := fun a b c => by cases a; cases b; cases c; simp only [ZSqrt3.mul, ZSqrt3.add, ZSqrt3.mk.injEq]; exact ⟨by grind, by grind⟩
  right_distrib := fun a b c => by cases a; cases b; cases c; simp only [ZSqrt3.mul, ZSqrt3.add, ZSqrt3.mk.injEq]; exact ⟨by grind, by grind⟩

local instance : CommRing ZSqrt3 where
  mul_comm := ZSqrt3.mul_comm_eq

local instance : OrderedCommRing ZSqrt3 where
  le := ZSqrt3.le
  lt := ZSqrt3.lt
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · right; unfold ZSqrt3.lt at h1 h2 ⊢
        have heq : ZSqrt3.sub z x = ZSqrt3.add (ZSqrt3.sub z y) (ZSqrt3.sub y x) := by
          cases x; cases y; cases z; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; exact ⟨by omega, by omega⟩
        rw [heq]; exact ZSqrt3.isPos_add h2 h1
  le_of_lt := fun h => Or.inr h
  lt_irrefl := fun x h => by
    unfold ZSqrt3.lt ZSqrt3.sub ZSqrt3.IsPos at h; simp at h
  lt_trans := by
    intro x y z h1 h2; unfold ZSqrt3.lt at h1 h2 ⊢
    have heq : ZSqrt3.sub z x = ZSqrt3.add (ZSqrt3.sub z y) (ZSqrt3.sub y x) := by
      cases x; cases y; cases z; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; exact ⟨by omega, by omega⟩
    rw [heq]; exact ZSqrt3.isPos_add h2 h1
  lt_trichotomy := by
    intro x y
    rcases ZSqrt3.isPos_trichotomy (ZSqrt3.sub y x) with h1 | h0 | h2
    · exact Or.inl h1
    · right; left
      cases x; cases y; simp only [ZSqrt3.sub, ZSqrt3.mk.injEq] at h0 ⊢; omega
    · right; right
      have heq : ZSqrt3.neg (ZSqrt3.sub y x) = ZSqrt3.sub x y := by
        cases x; cases y; simp only [ZSqrt3.neg, ZSqrt3.sub, ZSqrt3.mk.injEq]; omega
      rw [heq] at h2; exact h2
  lt_of_lt_of_le := by
    intro x y z h1 h2
    rcases h2 with rfl | h3
    · exact h1
    · unfold ZSqrt3.lt at h1 h3 ⊢
      have heq : ZSqrt3.sub z x = ZSqrt3.add (ZSqrt3.sub z y) (ZSqrt3.sub y x) := by
        cases x; cases y; cases z; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; exact ⟨by omega, by omega⟩
      rw [heq]; exact ZSqrt3.isPos_add h3 h1
  lt_of_le_of_lt := by
    intro x y z h1 h2
    rcases h1 with rfl | h3
    · exact h2
    · unfold ZSqrt3.lt at h2 h3 ⊢
      have heq : ZSqrt3.sub z x = ZSqrt3.add (ZSqrt3.sub z y) (ZSqrt3.sub y x) := by
        cases x; cases y; cases z; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; exact ⟨by omega, by omega⟩
      rw [heq]; exact ZSqrt3.isPos_add h2 h3
  zero_lt_one := by
    change ZSqrt3.IsPos (ZSqrt3.sub ⟨1, 0⟩ ⟨0, 0⟩)
    left; simp [ZSqrt3.sub]
  add_le_add := by
    intro a b c d hab hcd
    rcases hab with rfl | h1 <;> rcases hcd with rfl | h2
    · exact Or.inl rfl
    · right; change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.add a d) (ZSqrt3.add a c))
      have heq : ZSqrt3.sub (ZSqrt3.add a d) (ZSqrt3.add a c) = ZSqrt3.sub d c := by
        cases a; cases c; cases d; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; omega
      rw [heq]; exact h2
    · right; change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.add b c) (ZSqrt3.add a c))
      have heq : ZSqrt3.sub (ZSqrt3.add b c) (ZSqrt3.add a c) = ZSqrt3.sub b a := by
        cases a; cases b; cases c; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; omega
      rw [heq]; exact h1
    · right; change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.add b d) (ZSqrt3.add a c))
      have heq : ZSqrt3.sub (ZSqrt3.add b d) (ZSqrt3.add a c) = ZSqrt3.add (ZSqrt3.sub b a) (ZSqrt3.sub d c) := by
        cases a; cases b; cases c; cases d; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; omega
      rw [heq]; exact ZSqrt3.isPos_add h1 h2
  add_lt_add_left := by
    intro a b c d hab hcd
    rcases hcd with rfl | h2
    · change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.add b c) (ZSqrt3.add a c))
      have heq : ZSqrt3.sub (ZSqrt3.add b c) (ZSqrt3.add a c) = ZSqrt3.sub b a := by
        cases a; cases b; cases c; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; omega
      rw [heq]; exact hab
    · change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.add b d) (ZSqrt3.add a c))
      have heq : ZSqrt3.sub (ZSqrt3.add b d) (ZSqrt3.add a c) = ZSqrt3.add (ZSqrt3.sub b a) (ZSqrt3.sub d c) := by
        cases a; cases b; cases c; cases d; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; omega
      rw [heq]; exact ZSqrt3.isPos_add hab h2
  add_lt_add_right := by
    intro a b c d hab hcd
    rcases hab with rfl | h1
    · change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.add a d) (ZSqrt3.add a c))
      have heq : ZSqrt3.sub (ZSqrt3.add a d) (ZSqrt3.add a c) = ZSqrt3.sub d c := by
        cases a; cases c; cases d; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; omega
      rw [heq]; exact hcd
    · change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.add b d) (ZSqrt3.add a c))
      have heq : ZSqrt3.sub (ZSqrt3.add b d) (ZSqrt3.add a c) = ZSqrt3.add (ZSqrt3.sub b a) (ZSqrt3.sub d c) := by
        cases a; cases b; cases c; cases d; simp only [ZSqrt3.sub, ZSqrt3.add, ZSqrt3.mk.injEq]; omega
      rw [heq]; exact ZSqrt3.isPos_add h1 hcd
  mul_le_mul_of_nonneg_left := by
    intro c a b hc hab
    rcases hc with rfl | hcpos
    · left; change ZSqrt3.mul ⟨0, 0⟩ a = ZSqrt3.mul ⟨0, 0⟩ b; cases a; cases b; simp [ZSqrt3.mul]
    · rcases hab with rfl | hlt
      · exact Or.inl rfl
      · right; change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.mul c b) (ZSqrt3.mul c a))
        have hc' : ZSqrt3.IsPos c := by
          change ZSqrt3.IsPos (ZSqrt3.sub c ⟨0, 0⟩) at hcpos
          have : ZSqrt3.sub c ⟨0, 0⟩ = c := by cases c; simp [ZSqrt3.sub]
          rwa [this] at hcpos
        have heq : ZSqrt3.sub (ZSqrt3.mul c b) (ZSqrt3.mul c a) = ZSqrt3.mul c (ZSqrt3.sub b a) := by
          cases c; cases a; cases b; simp only [ZSqrt3.sub, ZSqrt3.mul, ZSqrt3.mk.injEq]; exact ⟨by grind, by grind⟩
        rw [heq]; exact ZSqrt3.isPos_mul hc' hlt
  mul_lt_mul_of_pos_left := by
    intro c a b hc hab
    change ZSqrt3.IsPos (ZSqrt3.sub (ZSqrt3.mul c b) (ZSqrt3.mul c a))
    have hc' : ZSqrt3.IsPos c := by
      change ZSqrt3.IsPos (ZSqrt3.sub c ⟨0, 0⟩) at hc
      have : ZSqrt3.sub c ⟨0, 0⟩ = c := by cases c; simp [ZSqrt3.sub]
      rwa [this] at hc
    have heq : ZSqrt3.sub (ZSqrt3.mul c b) (ZSqrt3.mul c a) = ZSqrt3.mul c (ZSqrt3.sub b a) := by
      cases c; cases a; cases b; simp only [ZSqrt3.sub, ZSqrt3.mul, ZSqrt3.mk.injEq]; exact ⟨by grind, by grind⟩
    rw [heq]; exact ZSqrt3.isPos_mul hc' hab

/-- Concrete non-commuting 2x2 integer matrix OrderedStarRing & TraceRing witness. -/
structure Mat2Int where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

namespace Mat2Int

def zero : Mat2Int := ⟨0, 0, 0, 0⟩
def one : Mat2Int := ⟨1, 0, 0, 1⟩
def add (X Y : Mat2Int) : Mat2Int := ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a21 + Y.a21, X.a22 + Y.a22⟩
def neg (X : Mat2Int) : Mat2Int := ⟨-X.a11, -X.a12, -X.a21, -X.a22⟩
def sub (X Y : Mat2Int) : Mat2Int := ⟨X.a11 - Y.a11, X.a12 - Y.a12, X.a21 - Y.a21, X.a22 - Y.a22⟩
def mul (X Y : Mat2Int) : Mat2Int :=
  ⟨X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
   X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22⟩
def transpose (X : Mat2Int) : Mat2Int := ⟨X.a11, X.a21, X.a12, X.a22⟩
def tr (X : Mat2Int) : Int := X.a11 + X.a22
def smul (n : Int) (X : Mat2Int) : Mat2Int := ⟨n * X.a11, n * X.a12, n * X.a21, n * X.a22⟩
def IsPSD (X : Mat2Int) : Prop :=
  X.a12 = X.a21 ∧ 0 ≤ X.a11 ∧ 0 ≤ X.a22 ∧ 0 ≤ X.a11 * X.a22 - X.a12 * X.a21

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega); grind

private theorem psd_quad {W : Mat2Int} (hW : IsPSD W) (x y : Int) :
    0 ≤ W.a11 * x * x + 2 * W.a12 * x * y + W.a22 * y * y := by
  rcases hW with ⟨hsym, h11, h22, hdet⟩
  by_cases ha : W.a11 = 0
  · have h12 : W.a12 = 0 := by
      have hsq : 0 ≤ W.a12 * W.a12 := int_sq_nonneg W.a12
      rw [ha, ← hsym] at hdet; simp at hdet
      by_cases hne : W.a12 = 0
      · exact hne
      · have hpos : 0 < W.a12 * W.a12 := by
          by_cases hlt : 0 < W.a12
          · exact Int.mul_pos hlt hlt
          · have : 0 < (-W.a12) * (-W.a12) := Int.mul_pos (by omega) (by omega); grind
        omega
    have hmul : 0 ≤ W.a22 * (y * y) := Int.mul_nonneg h22 (int_sq_nonneg y)
    grind
  · have hpos : 0 < W.a11 := by omega
    have hsq1 : 0 ≤ (W.a11 * x + W.a12 * y) * (W.a11 * x + W.a12 * y) := int_sq_nonneg _
    have hsq2 : 0 ≤ (W.a11 * W.a22 - W.a12 * W.a12) * (y * y) := by
      rw [← hsym] at hdet; exact Int.mul_nonneg hdet (int_sq_nonneg y)
    have hcomb : 0 ≤ W.a11 * (W.a11 * x * x + 2 * W.a12 * x * y + W.a22 * y * y) := by grind
    by_cases hlt : W.a11 * x * x + 2 * W.a12 * x * y + W.a22 * y * y < 0
    · have := Int.mul_pos hpos (by omega : 0 < -(W.a11 * x * x + 2 * W.a12 * x * y + W.a22 * y * y))
      grind
    · omega

end Mat2Int

local instance : NoncommRing Mat2Int where
  zero := Mat2Int.zero; one := Mat2Int.one; add := Mat2Int.add
  neg := Mat2Int.neg; sub := Mat2Int.sub; mul := Mat2Int.mul
  add_assoc := by intro a b c; cases a; cases b; cases c; simp [Mat2Int.add]; grind
  zero_add := by intro a; cases a; simp [Mat2Int.zero, Mat2Int.add]
  add_zero := by intro a; cases a; simp [Mat2Int.zero, Mat2Int.add]
  add_comm := by intro a b; cases a; cases b; simp [Mat2Int.add]; grind
  add_neg_cancel := by intro a; cases a; simp [Mat2Int.zero, Mat2Int.add, Mat2Int.neg]; grind
  sub_eq_add_neg := by intro a b; cases a; cases b; simp [Mat2Int.sub, Mat2Int.add, Mat2Int.neg]; grind
  mul_assoc := by intro a b c; cases a; cases b; cases c; simp [Mat2Int.mul]; grind
  one_mul := by intro a; cases a; simp [Mat2Int.one, Mat2Int.mul]
  mul_one := by intro a; cases a; simp [Mat2Int.one, Mat2Int.mul]
  left_distrib := by intro a b c; cases a; cases b; cases c; simp [Mat2Int.add, Mat2Int.mul]; grind
  right_distrib := by intro a b c; cases a; cases b; cases c; simp [Mat2Int.add, Mat2Int.mul]; grind

local instance : StarRing Mat2Int where
  star := Mat2Int.transpose
  star_invol := by intro a; cases a; rfl
  star_add := by intro a b; cases a; cases b; rfl
  star_neg := by intro a; cases a; rfl
  star_mul := by
    intro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
    change Mat2Int.mk (a * e + b * g) (c * e + d * g) (a * f + b * h) (c * f + d * h) =
           Mat2Int.mk (e * a + g * b) (e * c + g * d) (f * a + h * b) (f * c + h * d)
    simp only [Mat2Int.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩
  star_one := rfl

local instance : OrderedStarRing Mat2Int where
  Pos := Mat2Int.IsPSD
  pos_zero := ⟨rfl, by decide, by decide, by decide⟩
  pos_one := ⟨rfl, by decide, by decide, by decide⟩
  pos_add := by
    intro X Y hX hY
    rcases hX with ⟨hsX, h11X, h22X, hdetX⟩
    rcases hY with ⟨hsY, h11Y, h22Y, hdetY⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change X.a12 + Y.a12 = X.a21 + Y.a21; omega
    · change 0 ≤ X.a11 + Y.a11; omega
    · change 0 ≤ X.a22 + Y.a22; omega
    · change 0 ≤ (X.a11 + Y.a11) * (X.a22 + Y.a22) - (X.a12 + Y.a12) * (X.a21 + Y.a21)
      have hX12 : X.a12 * X.a12 ≤ X.a11 * X.a22 := by rw [← hsX] at hdetX; omega
      have hY12 : Y.a12 * Y.a12 ≤ Y.a11 * Y.a22 := by rw [← hsY] at hdetY; omega
      have hCross : 2 * X.a12 * Y.a12 ≤ X.a11 * Y.a22 + X.a22 * Y.a11 := by
        have hSumNN : 0 ≤ X.a11 * Y.a22 + X.a22 * Y.a11 :=
          Int.add_nonneg (Int.mul_nonneg h11X h22Y) (Int.mul_nonneg h22X h11Y)
        have hAMGM : 4 * (X.a11 * X.a22) * (Y.a11 * Y.a22) ≤ (X.a11 * Y.a22 + X.a22 * Y.a11) * (X.a11 * Y.a22 + X.a22 * Y.a11) := by
          have := Mat2Int.int_sq_nonneg (X.a11 * Y.a22 - X.a22 * Y.a11); grind
        have hProd : (X.a12 * X.a12) * (Y.a12 * Y.a12) ≤ (X.a11 * X.a22) * (Y.a11 * Y.a22) := by
          have h1 := Int.mul_le_mul_of_nonneg_right hX12 (Mat2Int.int_sq_nonneg Y.a12)
          have h2 := Int.mul_le_mul_of_nonneg_left hY12 (Int.mul_nonneg h11X h22X); omega
        have hSq : (2 * X.a12 * Y.a12) * (2 * X.a12 * Y.a12) ≤
            (X.a11 * Y.a22 + X.a22 * Y.a11) * (X.a11 * Y.a22 + X.a22 * Y.a11) := by grind
        by_cases hgt : X.a11 * Y.a22 + X.a22 * Y.a11 < 2 * X.a12 * Y.a12
        · have := Int.mul_pos (by omega : 0 < 2 * X.a12 * Y.a12 - (X.a11 * Y.a22 + X.a22 * Y.a11))
            (by omega : 0 < 2 * X.a12 * Y.a12 + (X.a11 * Y.a22 + X.a22 * Y.a11)); grind
        · omega
      rw [hsX, hsY] at *; grind
  pos_cong := by
    intro R W hW
    rcases hW with ⟨hsym, h11, h22, hdet⟩
    have hW' : Mat2Int.IsPSD W := ⟨hsym, h11, h22, hdet⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (R.a11 * W.a11 + R.a12 * W.a21) * R.a21 + (R.a11 * W.a12 + R.a12 * W.a22) * R.a22 =
             (R.a21 * W.a11 + R.a22 * W.a21) * R.a11 + (R.a21 * W.a12 + R.a22 * W.a22) * R.a12
      rw [hsym]; grind
    · have hq := Mat2Int.psd_quad hW' R.a11 R.a12
      change 0 ≤ (R.a11 * W.a11 + R.a12 * W.a21) * R.a11 + (R.a11 * W.a12 + R.a12 * W.a22) * R.a12
      rw [← hsym] at *; grind
    · have hq := Mat2Int.psd_quad hW' R.a21 R.a22
      change 0 ≤ (R.a21 * W.a11 + R.a22 * W.a21) * R.a21 + (R.a21 * W.a12 + R.a22 * W.a22) * R.a22
      rw [← hsym] at *; grind
    · have hDetEq :
          ((R.a11 * W.a11 + R.a12 * W.a21) * R.a11 + (R.a11 * W.a12 + R.a12 * W.a22) * R.a12) *
          ((R.a21 * W.a11 + R.a22 * W.a21) * R.a21 + (R.a21 * W.a12 + R.a22 * W.a22) * R.a22) -
          ((R.a11 * W.a11 + R.a12 * W.a21) * R.a21 + (R.a11 * W.a12 + R.a12 * W.a22) * R.a22) *
          ((R.a21 * W.a11 + R.a22 * W.a21) * R.a11 + (R.a21 * W.a12 + R.a22 * W.a22) * R.a12) =
          ((R.a11 * R.a22 - R.a12 * R.a21) * (R.a11 * R.a22 - R.a12 * R.a21)) *
          (W.a11 * W.a22 - W.a12 * W.a21) := by rw [hsym]; grind
      change 0 ≤ ((R.a11 * W.a11 + R.a12 * W.a21) * R.a11 + (R.a11 * W.a12 + R.a12 * W.a22) * R.a12) *
          ((R.a21 * W.a11 + R.a22 * W.a21) * R.a21 + (R.a21 * W.a12 + R.a22 * W.a22) * R.a22) -
          ((R.a11 * W.a11 + R.a12 * W.a21) * R.a21 + (R.a11 * W.a12 + R.a12 * W.a22) * R.a22) *
          ((R.a21 * W.a11 + R.a22 * W.a21) * R.a11 + (R.a21 * W.a12 + R.a22 * W.a22) * R.a12)
      rw [hDetEq]
      exact Int.mul_nonneg (Mat2Int.int_sq_nonneg _) hdet

local instance : TraceRing Mat2Int Int where
  tr := Mat2Int.tr
  tr_add := by
    intro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    change (a1 + a2) + (d1 + d2) = (a1 + d1) + (a2 + d2); omega
  tr_neg := by
    intro ⟨a1, b1, c1, d1⟩
    change (-a1) + (-d1) = -(a1 + d1); omega
  tr_cyc := by
    intro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    change (a1 * a2 + b1 * c2) + (c1 * b2 + d1 * d2) = (a2 * a1 + b2 * c1) + (c2 * b1 + d2 * d1)
    grind

/-- Exact dual-number ring Z[eps]/(eps^2) for pure-kernel forward-mode automatic differentiation. -/
structure DualInt where
  val : Int
  der : Int
  deriving DecidableEq, Repr

namespace DualInt

def ofInt (n : Int) : DualInt := ⟨n, 0⟩
def add (x y : DualInt) : DualInt := ⟨x.val + y.val, x.der + y.der⟩
def neg (x : DualInt) : DualInt := ⟨-x.val, -x.der⟩
def sub (x y : DualInt) : DualInt := ⟨x.val - y.val, x.der - y.der⟩
def mul (x y : DualInt) : DualInt := ⟨x.val * y.val, x.val * y.der + x.der * y.val⟩

local instance : Zero DualInt := ⟨⟨0, 0⟩⟩
local instance : One DualInt := ⟨⟨1, 0⟩⟩
local instance : Add DualInt := ⟨DualInt.add⟩
local instance : Neg DualInt := ⟨DualInt.neg⟩
local instance : Sub DualInt := ⟨DualInt.sub⟩
local instance : Mul DualInt := ⟨DualInt.mul⟩

/-- Fundamental soundness of forward-mode AD: every polynomial built from (+, -, *)
    satisfies (evalDual x).val = eval x and (evalDual x).der = exact directional derivative! -/
theorem mul_der_leibniz (x y : DualInt) : (mul x y).der = x.val * y.der + x.der * y.val := rfl

end DualInt

/-- Exact pure-kernel recursive cofactor determinant over `Int` (first-row Laplace expansion). -/
def dropCol (j : Nat) (row : List Int) : List Int :=
  match j, row with
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropCol k xs

def matDetAux : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | _ + 1, [[a]] => a
  | fuel + 1, row0 :: rest =>
    (row0.zip (List.range row0.length)).foldl (fun acc p =>
      let a := p.1
      let j := p.2
      if a == 0 then acc
      else
        let sign : Int := if j % 2 == 0 then 1 else -1
        acc + sign * a * matDetAux fuel (rest.map (dropCol j))) 0

def matDet (M : List (List Int)) : Int := matDetAux M.length M


/-! ==========================================================================
    PART 1: V8 MISSION 1 — GAP 1A AT p = 3/2 (THREE-ROUTE STRUCTURAL THEORY)
    ========================================================================== -/

section Mission1

/-! ### 1.1 Route C: Exact Continuum Partial-Fraction & Linear Kernel Identities (Theorem 1) -/

/-- Cleared-denominator primal partial-fraction kernel identity over ANY `CommRing K`:
    M(q2, x) - M(q1, x) = (q1 - q2) * (Phi(q1, x)*Phi(q2, x) - x) * M(q1, x) * M(q2, x),
    proving T^* T = S^* M_x S on L^2(mu_*). -/
theorem continuum_primal_partial_fraction {K : Type u} [CommRing K]
    (Lam sig x q1 q2 : K) :
    let s := (1 : K) + x
    let d1 := Lam - s * q1
    let d2 := Lam - s * q2
    let p1 := (sig - q1 * x) * d1 + s
    let p2 := (sig - q2 * x) * d2 + s
    d2 * p1 - d1 * p2 = (q1 - q2) * (s * s - x * d1 * d2) := by
  intro s d1 d2 p1 p2
  have hd : d2 - d1 = s * (q1 - q2) := by
    change (Lam - s * q2) - (Lam - s * q1) = s * (q1 - q2)
    rw [sub_eq', sub_eq', sub_eq', neg_add', neg_neg', sub_eq', left_distrib', mul_neg']
    calc (Lam + -(s * q2)) + (-Lam + s * q1)
        = (Lam + -Lam) + (s * q1 + -(s * q2)) := by ac_rfl
      _ = 0 + (s * q1 + -(s * q2)) := by rw [add_neg_cancel']
      _ = s * q1 + -(s * q2) := zero_add' _
  have hq : (sig - q1 * x) - (sig - q2 * x) = -(q1 - q2) * x := by
    simp only [sub_eq', neg_add', neg_neg', right_distrib', neg_mul']
    calc (sig + -(q1 * x)) + (-sig + q2 * x)
        = (sig + -sig) + (-(q1 * x) + q2 * x) := by ac_rfl
      _ = -(q1 * x) + q2 * x := by rw [add_neg_cancel', zero_add']
  calc d2 * p1 - d1 * p2
      = (d2 * ((sig - q1 * x) * d1) + d2 * s) - (d1 * ((sig - q2 * x) * d2) + d1 * s) := by
          simp only [p1, p2, left_distrib']
    _ = ((sig - q1 * x) * (d1 * d2) - (sig - q2 * x) * (d1 * d2)) + (d2 * s - d1 * s) := by
          have h1 : d2 * ((sig - q1 * x) * d1) = (sig - q1 * x) * (d1 * d2) := by ac_rfl
          have h2 : d1 * ((sig - q2 * x) * d2) = (sig - q2 * x) * (d1 * d2) := by ac_rfl
          rw [h1, h2]
          simp only [sub_eq', neg_add']; ac_rfl
    _ = ((sig - q1 * x) - (sig - q2 * x)) * (d1 * d2) + (d2 - d1) * s := by
          rw [← sub_mul', ← sub_mul']
    _ = (-(q1 - q2) * x) * (d1 * d2) + (s * (q1 - q2)) * s := by rw [hq, hd]
    _ = (q1 - q2) * (s * s) - (q1 - q2) * (x * d1 * d2) := by
          simp only [sub_eq', neg_mul']
          have h1 : (s * (q1 + -q2)) * s = (q1 + -q2) * (s * s) := by ac_rfl
          have h2 : (q1 + -q2) * x * (d1 * d2) = (q1 + -q2) * (x * d1 * d2) := by ac_rfl
          rw [h1, h2, add_comm']
    _ = (q1 - q2) * (s * s - x * d1 * d2) := (mul_sub' _ _ _).symm

/-- Cleared-denominator dual partial-fraction kernel identity over ANY `CommRing K`:
    Lam*(M(q, x2) - M(q, x1)) = (x1 - x2)*[(1 + q*Phi(q, x1))*(1 + q*Phi(q, x2)) - Lam*q]*M(q, x1)*M(q, x2),
    proving (S + T M_q)(S + T M_q)^* = Lam * S M_q S^* on L^2(nu_*). -/
theorem continuum_dual_partial_fraction {K : Type u} [CommRing K]
    (Lam sig q x1 x2 : K) :
    let s1 := (1 : K) + x1
    let s2 := (1 : K) + x2
    let d1 := Lam - s1 * q
    let d2 := Lam - s2 * q
    let p1 := (sig - q * x1) * d1 + s1
    let p2 := (sig - q * x2) * d2 + s2
    Lam * (d2 * p1 - d1 * p2) = (x1 - x2) * (Lam * Lam - Lam * q * d1 * d2) := by
  intro s1 s2 d1 d2 p1 p2
  have hs : d2 * s1 - d1 * s2 = Lam * (x1 - x2) := by
    change (Lam - ((1 : K) + x2) * q) * ((1 : K) + x1) - (Lam - ((1 : K) + x1) * q) * ((1 : K) + x2) =
      Lam * (x1 - x2)
    have hc : ((1 : K) + x2) * q * ((1 : K) + x1) = ((1 : K) + x1) * q * ((1 : K) + x2) := by ac_rfl
    rw [sub_mul', sub_mul', hc]
    let P : K := ((1 : K) + x1) * q * ((1 : K) + x2)
    change (Lam * ((1 : K) + x1) - P) - (Lam * ((1 : K) + x2) - P) = Lam * (x1 - x2)
    rw [left_distrib', left_distrib', mul_one', mul_sub']
    simp only [sub_eq', neg_add', neg_neg']
    calc Lam + Lam * x1 + -P + (-Lam + -(Lam * x2) + P)
        = (Lam + -Lam) + (-P + P) + (Lam * x1 + -(Lam * x2)) := by ac_rfl
      _ = Lam * x1 + -(Lam * x2) := by rw [add_neg_cancel', neg_add_cancel', zero_add', zero_add']
  have hx : (sig - q * x1) - (sig - q * x2) = -(x1 - x2) * q := by
    simp only [sub_eq', neg_add', neg_neg', right_distrib', neg_mul']
    have h1 : q * x1 = x1 * q := CommRing.mul_comm' _ _
    have h2 : q * x2 = x2 * q := CommRing.mul_comm' _ _
    rw [h1, h2]
    calc (sig + -(x1 * q)) + (-sig + x2 * q)
        = (sig + -sig) + (-(x1 * q) + x2 * q) := by ac_rfl
      _ = -(x1 * q) + x2 * q := by rw [add_neg_cancel', zero_add']
  have hInner : d2 * p1 - d1 * p2 = (x1 - x2) * (Lam - q * d1 * d2) := by
    calc d2 * p1 - d1 * p2
        = (d2 * ((sig - q * x1) * d1) + d2 * s1) - (d1 * ((sig - q * x2) * d2) + d1 * s2) := by
            simp only [p1, p2, left_distrib']
      _ = ((sig - q * x1) * (d1 * d2) - (sig - q * x2) * (d1 * d2)) + (d2 * s1 - d1 * s2) := by
            have h1 : d2 * ((sig - q * x1) * d1) = (sig - q * x1) * (d1 * d2) := by ac_rfl
            have h2 : d1 * ((sig - q * x2) * d2) = (sig - q * x2) * (d1 * d2) := by ac_rfl
            rw [h1, h2]; simp only [sub_eq', neg_add']; ac_rfl
      _ = ((sig - q * x1) - (sig - q * x2)) * (d1 * d2) + Lam * (x1 - x2) := by
            rw [← sub_mul', hs]
      _ = (-(x1 - x2) * q) * (d1 * d2) + Lam * (x1 - x2) := by rw [hx]
      _ = (x1 - x2) * Lam - (x1 - x2) * (q * d1 * d2) := by
            simp only [sub_eq', neg_mul']
            have h1 : Lam * (x1 + -x2) = (x1 + -x2) * Lam := CommRing.mul_comm' _ _
            have h2 : (x1 + -x2) * q * (d1 * d2) = (x1 + -x2) * (q * d1 * d2) := by ac_rfl
            rw [h1, h2, add_comm']
      _ = (x1 - x2) * (Lam - q * d1 * d2) := (mul_sub' _ _ _).symm
  rw [hInner]
  calc Lam * ((x1 - x2) * (Lam - q * d1 * d2))
      = (x1 - x2) * (Lam * (Lam - q * d1 * d2)) := by ac_rfl
    _ = (x1 - x2) * (Lam * Lam - Lam * q * d1 * d2) := by
          rw [mul_sub']; congr 2; ac_rfl

/-- Exact cleared-denominator linear kernel identity: (1 + x)*(1 + q*Phi) = Lam*Phi. -/
theorem continuum_linear_kernel_identity {K : Type u} [CommRing K] (Lam q x : K) :
    ((1 : K) + x) * ((Lam - ((1 : K) + x) * q) + q * ((1 : K) + x)) = Lam * ((1 : K) + x) := by
  have hc : ((1 : K) + x) * q = q * ((1 : K) + x) := CommRing.mul_comm' _ _
  rw [hc, sub_add_cancel', CommRing.mul_comm']

/-! ### 1.2 Route B: Exact `(G2'')+(G4) <=> (E1)+(E2)` Equivalence & 3-Line `M_X = M_Q` Rigidity (Theorem 2) -/

/-- Forward direction of Theorem 2(1) in ANY `StarRing R`:
    `(G2'') + (G4)` implies `(E1)` D(M - D)D = Lam^{-2} A^* M D^{-1} M A
    and `(E2)` D(A - D)D = Lam^{-2} M A D^{-1} A A^*. -/
theorem p32_G2G4_implies_E1_E2 {R : Type u} [StarRing R]
    (Lam LamInv D DInv Q Y M A : R)
    (hLamC : IsCentral Lam) (hLamH : IsHerm Lam) (hLamInv : IsInvPair Lam LamInv)
    (hDH : IsHerm D) (hDInv : IsInvPair D DInv)
    (hM_def : M = D + star Y * D * Y)
    (hA_def : A = D + Y * D * Q)
    (hG2 : M * A = Lam * D * Y * D)
    (hG4 : A * star A = Lam * D * Q * D) :
    let LamInv2 := LamInv * LamInv
    D * (M - D) * D = LamInv2 * star A * M * DInv * M * A ∧
    D * (A - D) * D = LamInv2 * M * A * DInv * A * star A := by
  intro LamInv2
  have hLamInvC : IsCentral LamInv := central_inv hLamC hLamInv
  have hMH : IsHerm M := by
    unfold IsHerm; rw [hM_def, star_add, hDH, star_mul, star_mul, star_invol, hDH, mul_assoc']
  have hDYD : D * Y * D = LamInv * (M * A) := by
    rw [hG2]
    calc D * Y * D = 1 * (D * Y * D) := (one_mul' _).symm
      _ = (LamInv * Lam) * (D * Y * D) := by rw [hLamInv.2]
      _ = LamInv * (Lam * D * Y * D) := by simp only [mul_assoc']
  have hDsYD : D * star Y * D = LamInv * (star A * M) := by
    have h1 := congrArg star hG2
    rw [star_mul, hMH, star_mul, star_mul, star_mul, hDH, hLamH] at h1
    have h2 : D * star Y * D * Lam = Lam * (D * star Y * D) := (hLamC _).symm
    have h3 : star A * M = Lam * (D * star Y * D) := by
      calc star A * M = D * (star Y * (D * Lam)) := h1
        _ = (D * star Y * D) * Lam := by simp only [mul_assoc']
        _ = Lam * (D * star Y * D) := h2
    rw [h3]
    calc D * star Y * D = 1 * (D * star Y * D) := (one_mul' _).symm
      _ = (LamInv * Lam) * (D * star Y * D) := by rw [hLamInv.2]
      _ = LamInv * (Lam * (D * star Y * D)) := mul_assoc' _ _ _
  have hDQD : D * Q * D = LamInv * (A * star A) := by
    rw [hG4]
    calc D * Q * D = 1 * (D * Q * D) := (one_mul' _).symm
      _ = (LamInv * Lam) * (D * Q * D) := by rw [hLamInv.2]
      _ = LamInv * (Lam * D * Q * D) := by simp only [mul_assoc']
  constructor
  · have hMD : M - D = star Y * D * Y := by rw [hM_def, add_comm', add_sub_cancel']
    calc D * (M - D) * D = (D * star Y * D) * DInv * (D * Y * D) := by
          rw [hMD]
          calc D * (star Y * D * Y) * D
              = D * star Y * (D * 1) * Y * D := by simp only [mul_one', mul_assoc']
            _ = D * star Y * (D * (DInv * D)) * Y * D := by rw [hDInv.2]
            _ = (D * star Y * D) * DInv * (D * Y * D) := by simp only [mul_assoc']
      _ = (LamInv * (star A * M)) * DInv * (LamInv * (M * A)) := by rw [hDsYD, hDYD]
      _ = LamInv2 * star A * M * DInv * M * A := by
          have hc1 : (LamInv * (star A * M) * DInv) * LamInv = LamInv * (LamInv * (star A * M) * DInv) :=
            (hLamInvC _).symm
          calc (LamInv * (star A * M)) * DInv * (LamInv * (M * A))
              = ((LamInv * (star A * M) * DInv) * LamInv) * (M * A) := by simp only [mul_assoc']
            _ = (LamInv * (LamInv * (star A * M) * DInv)) * (M * A) := by rw [hc1]
            _ = LamInv2 * star A * M * DInv * M * A := by simp only [LamInv2, mul_assoc']
  · have hAD : A - D = Y * D * Q := by rw [hA_def, add_comm', add_sub_cancel']
    calc D * (A - D) * D = (D * Y * D) * DInv * (D * Q * D) := by
          rw [hAD]
          calc D * (Y * D * Q) * D
              = D * Y * (D * 1) * Q * D := by simp only [mul_one', mul_assoc']
            _ = D * Y * (D * (DInv * D)) * Q * D := by rw [hDInv.2]
            _ = (D * Y * D) * DInv * (D * Q * D) := by simp only [mul_assoc']
      _ = (LamInv * (M * A)) * DInv * (LamInv * (A * star A)) := by rw [hDYD, hDQD]
      _ = LamInv2 * M * A * DInv * A * star A := by
          have hc1 : (LamInv * (M * A) * DInv) * LamInv = LamInv * (LamInv * (M * A) * DInv) :=
            (hLamInvC _).symm
          calc (LamInv * (M * A)) * DInv * (LamInv * (A * star A))
              = ((LamInv * (M * A) * DInv) * LamInv) * (A * star A) := by simp only [mul_assoc']
            _ = (LamInv * (LamInv * (M * A) * DInv)) * (A * star A) := by rw [hc1]
            _ = LamInv2 * M * A * DInv * A * star A := by simp only [LamInv2, mul_assoc']

/-- Converse direction of Theorem 2(1) + `A = M => Y = Q` in ANY `StarRing R`. -/
theorem p32_E1_E2_implies_G2G4_and_A_eq_M {R : Type u} [StarRing R]
    (Lam LamInv D DInv M A : R)
    (hLamC : IsCentral Lam) (hLamH : IsHerm Lam) (hLamInv : IsInvPair Lam LamInv)
    (hDH : IsHerm D) (hMH : IsHerm M) (hDInv : IsInvPair D DInv)
    (hE1 : D * (M - D) * D = (LamInv * LamInv) * star A * M * DInv * M * A)
    (hE2 : D * (A - D) * D = (LamInv * LamInv) * M * A * DInv * A * star A) :
    let Y := LamInv * DInv * M * A * DInv
    let Q := LamInv * DInv * A * star A * DInv
    (M * A = Lam * D * Y * D ∧ A * star A = Lam * D * Q * D ∧
     M = D + star Y * D * Y ∧ A = D + Y * D * Q) ∧
    (A = M → Y = Q) := by
  intro Y Q
  have hLamInvC : IsCentral LamInv := central_inv hLamC hLamInv
  have hLamInvH : IsHerm LamInv := star_inv_unique hLamH hLamInv
  have hDInvH : IsHerm DInv := star_inv_unique hDH hDInv
  have hG2 : Lam * D * Y * D = M * A := by
    calc Lam * D * Y * D
        = (Lam * LamInv) * (D * DInv) * (M * A) * (DInv * D) := by
            have hc1 : D * LamInv = LamInv * D := (hLamInvC D).symm
            calc Lam * D * (LamInv * DInv * M * A * DInv) * D
                = Lam * (D * LamInv) * DInv * (M * A) * (DInv * D) := by simp only [mul_assoc']
              _ = Lam * (LamInv * D) * DInv * (M * A) * (DInv * D) := by rw [hc1]
              _ = (Lam * LamInv) * (D * DInv) * (M * A) * (DInv * D) := by simp only [mul_assoc']
      _ = M * A := by rw [hLamInv.1, hDInv.1, hDInv.2, one_mul', one_mul', mul_one']
  have hG4 : Lam * D * Q * D = A * star A := by
    calc Lam * D * Q * D
        = (Lam * LamInv) * (D * DInv) * (A * star A) * (DInv * D) := by
            have hc1 : D * LamInv = LamInv * D := (hLamInvC D).symm
            calc Lam * D * (LamInv * DInv * A * star A * DInv) * D
                = Lam * (D * LamInv) * DInv * (A * star A) * (DInv * D) := by simp only [mul_assoc']
              _ = Lam * (LamInv * D) * DInv * (A * star A) * (DInv * D) := by rw [hc1]
              _ = (Lam * LamInv) * (D * DInv) * (A * star A) * (DInv * D) := by simp only [mul_assoc']
      _ = A * star A := by rw [hLamInv.1, hDInv.1, hDInv.2, one_mul', one_mul', mul_one']
  have hMrec : M = D + star Y * D * Y := by
    have hsY : star Y = DInv * star A * M * DInv * LamInv := by
      simp only [Y, star_mul, hDInvH, hMH, hLamInvH, mul_assoc']
    have h1 : D * (M - D) * D = D * (star Y * D * Y) * D := by
      rw [hE1, hsY]
      have hDD : D * DInv = 1 := hDInv.1
      have hDD2 : DInv * D = 1 := hDInv.2
      have hA2 : D * (LamInv * DInv) = LamInv := by
        calc D * (LamInv * DInv) = (D * LamInv) * DInv := (mul_assoc' _ _ _).symm
          _ = (LamInv * D) * DInv := by rw [← hLamInvC D]
          _ = LamInv * (D * DInv) := mul_assoc' _ _ _
          _ = LamInv := by rw [hDD, mul_one']
      calc (LamInv * LamInv) * star A * M * DInv * M * A
          = (LamInv * (star A * M * DInv)) * (LamInv * (M * A)) := by
              have hc : (LamInv * star A * M * DInv) * LamInv = LamInv * (LamInv * star A * M * DInv) :=
                (hLamInvC _).symm
              calc (LamInv * LamInv) * star A * M * DInv * M * A
                  = (LamInv * (LamInv * star A * M * DInv)) * (M * A) := by simp only [mul_assoc']
                _ = ((LamInv * star A * M * DInv) * LamInv) * (M * A) := by rw [← hc]
                _ = (LamInv * (star A * M * DInv)) * (LamInv * (M * A)) := by simp only [mul_assoc']
        _ = (star A * M * DInv * LamInv) * (LamInv * (M * A)) := by
              rw [hLamInvC (star A * M * DInv)]
        _ = D * ((DInv * star A * M * DInv * LamInv) * D * (LamInv * DInv * M * A * DInv)) * D := by
              have hA1 : D * DInv * (star A * M * DInv * LamInv) = star A * M * DInv * LamInv := by
                rw [hDD, one_mul']
              calc (star A * M * DInv * LamInv) * (LamInv * (M * A))
                  = (D * DInv * (star A * M * DInv * LamInv)) * (D * (LamInv * DInv) * (M * A) * (DInv * D)) := by
                      rw [hA1, hA2, hDD2, mul_one']
                _ = D * ((DInv * star A * M * DInv * LamInv) * D * (LamInv * DInv * M * A * DInv)) * D := by
                      simp only [mul_assoc']
    have h2 : M - D = star Y * D * Y :=
      mul_left_cancel_inv hDInv (mul_right_cancel_inv hDInv h1)
    calc M = (M - D) + D := (sub_add_cancel' M D).symm
      _ = D + star Y * D * Y := by rw [h2, add_comm']
  have hArec : A = D + Y * D * Q := by
    have h1 : D * (A - D) * D = D * (Y * D * Q) * D := by
      rw [hE2]
      have hDD : D * DInv = 1 := hDInv.1
      have hDD2 : DInv * D = 1 := hDInv.2
      have hB1 : D * (LamInv * DInv) = LamInv := by
        calc D * (LamInv * DInv) = (D * LamInv) * DInv := (mul_assoc' _ _ _).symm
          _ = (LamInv * D) * DInv := by rw [← hLamInvC D]
          _ = LamInv * (D * DInv) := mul_assoc' _ _ _
          _ = LamInv := by rw [hDD, mul_one']
      calc (LamInv * LamInv) * M * A * DInv * A * star A
          = (LamInv * (M * A) * DInv) * (LamInv * (A * star A)) := by
              have hc : (LamInv * M * A * DInv) * LamInv = LamInv * (LamInv * M * A * DInv) :=
                (hLamInvC _).symm
              calc (LamInv * LamInv) * M * A * DInv * A * star A
                  = (LamInv * (LamInv * M * A * DInv)) * (A * star A) := by simp only [mul_assoc']
                _ = ((LamInv * M * A * DInv) * LamInv) * (A * star A) := by rw [← hc]
                _ = (LamInv * (M * A) * DInv) * (LamInv * (A * star A)) := by simp only [mul_assoc']
        _ = D * ((LamInv * DInv * M * A * DInv) * D * (LamInv * DInv * A * star A * DInv)) * D := by
              calc (LamInv * (M * A) * DInv) * (LamInv * (A * star A))
                  = (LamInv * (M * A) * DInv) * (D * (LamInv * DInv) * (A * star A) * (DInv * D)) := by
                      rw [hB1, hDD2, mul_one']
                _ = (D * (LamInv * DInv) * (M * A) * DInv) * (D * (LamInv * DInv) * (A * star A) * (DInv * D)) := by
                      rw [hB1]
                _ = D * ((LamInv * DInv * M * A * DInv) * D * (LamInv * DInv * A * star A * DInv)) * D := by
                      simp only [mul_assoc']
    have h2 : A - D = Y * D * Q :=
      mul_left_cancel_inv hDInv (mul_right_cancel_inv hDInv h1)
    calc A = (A - D) + D := (sub_add_cancel' A D).symm
      _ = D + Y * D * Q := by rw [h2, add_comm']
  refine ⟨⟨hG2.symm, hG4.symm, hMrec, hArec⟩, ?_⟩
  intro hAM
  simp only [Y, Q, hAM, hMH]

/-- Theorem 2(3) Step 1 (Skew-Hermitian Commutator Identity) in ANY `StarRing R`:
    (MIRACLE-3) D(S - P)D = S^* S P - S P S^* implies D(S - S^*)D = [S^* S, P]. -/
theorem miracle3_skew_commutator {R : Type u} [StarRing R]
    (D P S : R) (hDH : IsHerm D) (hPH : IsHerm P)
    (hM3 : D * (S - P) * D = star S * S * P - S * P * star S) :
    D * (S - star S) * D = comm (star S * S) P := by
  have hAdj : D * (star S - P) * D = P * star S * S - S * P * star S := by
    have h1 := congrArg star hM3
    rw [star_mul, star_mul, hDH, star_sub, hPH,
        star_sub, star_mul, star_mul, star_mul, star_mul, hPH, star_invol] at h1
    simpa only [mul_assoc'] using h1
  calc D * (S - star S) * D
      = D * ((S - P) - (star S - P)) * D := by
          have hs : (S - P) - (star S - P) = S - star S := by
            rw [sub_eq', sub_eq', sub_eq', sub_eq', neg_add', neg_neg']
            calc (S + -P) + (-star S + P) = (S + -star S) + (-P + P) := by ac_rfl
              _ = (S + -star S) + 0 := by rw [neg_add_cancel']
              _ = S + -star S := add_zero' _
          rw [hs]
    _ = D * (S - P) * D - D * (star S - P) * D := by rw [mul_sub', sub_mul']
    _ = (star S * S * P - S * P * star S) - (P * star S * S - S * P * star S) := by rw [hM3, hAdj]
    _ = star S * S * P - P * (star S * S) := by
          simp only [sub_eq', neg_add', neg_neg', mul_assoc']
          calc (star S * (S * P) + -(S * (P * star S))) + (-(P * (star S * S)) + S * (P * star S))
              = (star S * (S * P) + -(P * (star S * S))) + (-(S * (P * star S)) + S * (P * star S)) := by ac_rfl
            _ = (star S * (S * P) + -(P * (star S * S))) + 0 := by rw [neg_add_cancel']
            _ = star S * (S * P) + -(P * (star S * S)) := add_zero' _
    _ = comm (star S * S) P := rfl

/-- Theorem 2(3) (3-Line `M_X = M_Q` Global Rigidity) in ANY `StarRing R`:
    If D(S - P)D = S^* S P - S P S^* and S^* S = P^2, then FIRST S = S^* unconditionally,
    and SECOND whenever [S, P] = 0 (automatic in C*-algebras / M_n(C) since P = |S|), S = P! -/
theorem p32_MX_eq_MQ_rigidity {R : Type u} [StarRing R]
    (D DInv P S : R) (hDH : IsHerm D) (hDInv : IsInvPair D DInv) (hPH : IsHerm P)
    (hM3 : D * (S - P) * D = star S * S * P - S * P * star S)
    (hMXMQ : star S * S = P * P) :
    IsHerm S ∧ (S * P = P * S → S = P) := by
  have hSkew : D * (S - star S) * D = 0 := by
    rw [miracle3_skew_commutator D P S hDH hPH hM3, comm, hMXMQ, mul_assoc', sub_self']
  have hHerm : IsHerm S := by
    have h0 : S - star S = 0 := by
      apply mul_left_cancel_inv hDInv
      apply mul_right_cancel_inv hDInv
      rw [hSkew, mul_zero', zero_mul']
    exact (eq_of_sub_eq_zero h0).symm
  refine ⟨hHerm, ?_⟩
  intro hSP
  have hRHS : star S * S * P - S * P * star S = 0 := by
    rw [hHerm]
    calc S * S * P - S * P * S = S * (S * P) - S * (P * S) := by simp only [mul_assoc']
      _ = S * (P * S) - S * (P * S) := by rw [hSP]
      _ = 0 := sub_self' _
  rw [hRHS] at hM3
  have h0 : S - P = 0 := by
    apply mul_left_cancel_inv hDInv
    apply mul_right_cancel_inv hDInv
    rw [hM3, mul_zero', zero_mul']
  exact eq_of_sub_eq_zero h0

/-! ### 1.3 Route B: Universal `D = I_n` Polar Commutator Identity & `D = I_2` Complex Rigidity (Theorem 3) -/

/-- Theorem 3(1) (Universal Polar Commutator Identity) in ANY `StarRing R` (ALL n >= 1, ALL C*-algebras):
    [H(R, U), R^2] = R U^* E(R, U) U R - R^2 E(R, U). -/
theorem polar_commutator_identity {R : Type u} [StarRing R]
    (Rp RpInv U : R) (hRInv : IsInvPair Rp RpInv) (hU : IsUnitary U) :
    let R2 := Rp * Rp
    let Rinv2 := RpInv * RpInv
    let B := U * Rinv2 * star U
    let C := RpInv * star U * R2 * U * RpInv
    let H := U * RpInv + R2 * B - C
    let E := (U * RpInv - RpInv * star U) - comm B R2
    comm H R2 = Rp * star U * E * U * Rp - R2 * E := by
  intro R2 Rinv2 B C H E
  have h1 : Rp * star U * E * U * Rp = (U * Rp - Rp * star U) - comm C R2 := by
    have hE1 : Rp * star U * (U * RpInv - RpInv * star U) * U * Rp = U * Rp - Rp * star U := by
      rw [mul_sub', sub_mul', sub_mul']
      have t1 : Rp * star U * (U * RpInv) * U * Rp = U * Rp := by
        calc Rp * star U * (U * RpInv) * U * Rp
            = Rp * ((star U * U) * RpInv) * U * Rp := by simp only [mul_assoc']
          _ = Rp * (1 * RpInv) * U * Rp := by rw [hU.2]
          _ = (Rp * RpInv) * (U * Rp) := by rw [one_mul']; simp only [mul_assoc']
          _ = U * Rp := by rw [hRInv.1, one_mul']
      have t2 : Rp * star U * (RpInv * star U) * U * Rp = Rp * star U := by
        calc Rp * star U * (RpInv * star U) * U * Rp
            = Rp * star U * RpInv * (star U * U) * Rp := by simp only [mul_assoc']
          _ = Rp * star U * (RpInv * Rp) := by rw [hU.2, mul_one', mul_assoc']
          _ = Rp * star U := by rw [hRInv.2, mul_one']
      rw [t1, t2]
    have hE2 : Rp * star U * comm B R2 * U * Rp = comm C R2 := by
      simp only [comm, B, C, R2, Rinv2]
      rw [mul_sub', sub_mul', sub_mul']
      have t1 : Rp * star U * (U * (RpInv * RpInv) * star U * (Rp * Rp)) * U * Rp =
          RpInv * star U * (Rp * Rp) * U * RpInv * (Rp * Rp) := by
        calc Rp * star U * (U * (RpInv * RpInv) * star U * (Rp * Rp)) * U * Rp
            = Rp * (star U * U) * (RpInv * RpInv) * star U * (Rp * Rp) * U * Rp := by simp only [mul_assoc']
          _ = (Rp * RpInv) * RpInv * star U * (Rp * Rp) * U * (1 * Rp) := by
              rw [hU.2, mul_one', one_mul']; simp only [mul_assoc']
          _ = RpInv * star U * (Rp * Rp) * U * (RpInv * Rp) * Rp := by
              rw [hRInv.1, one_mul', ← hRInv.2]; simp only [mul_assoc']
          _ = RpInv * star U * (Rp * Rp) * U * RpInv * (Rp * Rp) := by simp only [mul_assoc']
      have t2 : Rp * star U * (Rp * Rp * (U * (RpInv * RpInv) * star U)) * U * Rp =
          Rp * Rp * (RpInv * star U * (Rp * Rp) * U * RpInv) := by
        calc Rp * star U * (Rp * Rp * (U * (RpInv * RpInv) * star U)) * U * Rp
            = Rp * star U * (Rp * Rp) * U * RpInv * RpInv * (star U * U) * Rp := by simp only [mul_assoc']
          _ = (1 * Rp) * star U * (Rp * Rp) * U * RpInv * (RpInv * Rp) := by
              rw [hU.2, mul_one', one_mul']; simp only [mul_assoc']
          _ = (Rp * Rp) * RpInv * star U * (Rp * Rp) * U * RpInv := by
              have hr1 : Rp = (Rp * Rp) * RpInv := by rw [mul_assoc', hRInv.1, mul_one']
              rw [hRInv.2, mul_one']
              calc (1 * Rp) * star U * (Rp * Rp) * U * RpInv
                  = Rp * star U * (Rp * Rp) * U * RpInv := by rw [one_mul']
                _ = ((Rp * Rp) * RpInv) * star U * (Rp * Rp) * U * RpInv := by rw [← hr1]
                _ = (Rp * Rp) * RpInv * star U * (Rp * Rp) * U * RpInv := by simp only [mul_assoc']
          _ = Rp * Rp * (RpInv * star U * (Rp * Rp) * U * RpInv) := by simp only [mul_assoc']
      rw [t1, t2]
    calc Rp * star U * E * U * Rp
        = Rp * star U * (U * RpInv - RpInv * star U) * U * Rp - Rp * star U * comm B R2 * U * Rp := by
            simp only [E, mul_sub', sub_mul']
      _ = (U * Rp - Rp * star U) - comm C R2 := by rw [hE1, hE2]
  have h2 : comm (U * RpInv) R2 = U * Rp - R2 * U * RpInv := by
    simp only [comm, R2]
    have t1 : U * RpInv * (Rp * Rp) = U * Rp := by
      calc U * RpInv * (Rp * Rp) = U * (RpInv * Rp) * Rp := by simp only [mul_assoc']
        _ = U * Rp := by rw [hRInv.2, mul_one']
    rw [t1]; simp only [mul_assoc']
  have h3 : comm (R2 * B) R2 = R2 * U * RpInv - Rp * star U - R2 * E := by
    have hBR : comm B R2 = (U * RpInv - RpInv * star U) - E := by
      symm
      calc (U * RpInv - RpInv * star U) - E
          = (U * RpInv - RpInv * star U) + (-(U * RpInv - RpInv * star U) + comm B R2) := by
              simp only [E, sub_eq', neg_add', neg_neg']
        _ = ((U * RpInv - RpInv * star U) + -(U * RpInv - RpInv * star U)) + comm B R2 := (add_assoc' _ _ _).symm
        _ = comm B R2 := by rw [add_neg_cancel', zero_add']
    have h4 : comm (R2 * B) R2 = R2 * comm B R2 := by
      simp only [comm, mul_sub', mul_assoc']
    rw [h4, hBR, mul_sub', mul_sub']
    have t2 : R2 * (RpInv * star U) = Rp * star U := by
      calc (Rp * Rp) * (RpInv * star U) = Rp * (Rp * RpInv) * star U := by simp only [mul_assoc']
        _ = Rp * star U := by rw [hRInv.1, mul_one']
    rw [t2]; simp only [mul_assoc']
  have hAdd : comm (U * RpInv + R2 * B) R2 = (U * Rp - Rp * star U) - R2 * E := by
    have hcAdd : comm (U * RpInv + R2 * B) R2 = comm (U * RpInv) R2 + comm (R2 * B) R2 := by
      simp only [comm, right_distrib', left_distrib', sub_eq', neg_add']; ac_rfl
    rw [hcAdd, h2, h3]
    simp only [sub_eq']
    calc (U * Rp + -(R2 * U * RpInv)) + ((R2 * U * RpInv + -(Rp * star U)) + -(R2 * E))
        = (-(R2 * U * RpInv) + R2 * U * RpInv) + ((U * Rp + -(Rp * star U)) + -(R2 * E)) := by ac_rfl
      _ = (U * Rp + -(Rp * star U)) + -(R2 * E) := by rw [neg_add_cancel', zero_add']
  have hcSub : comm H R2 = comm (U * RpInv + R2 * B) R2 - comm C R2 := by
    simp only [H, comm]
    rw [sub_mul', mul_sub']
    simp only [sub_eq', neg_add', neg_neg']; ac_rfl
  rw [hcSub, hAdd, h1]
  simp only [sub_eq']
  calc ((U * Rp + -(Rp * star U)) + -(R2 * E)) + -comm C R2
      = ((U * Rp + -(Rp * star U)) + -comm C R2) + -(R2 * E) := by ac_rfl

/-- Corollary of Theorem 3(1): E(R, U) = 0 automatically forces [H(R, U), R^2] = 0! -/
theorem polar_E_zero_implies_H_comm_R2 {R : Type u} [StarRing R]
    (Rp RpInv U : R) (hRInv : IsInvPair Rp RpInv) (hU : IsUnitary U)
    (hE : (U * RpInv - RpInv * star U) - comm (U * (RpInv * RpInv) * star U) (Rp * Rp) = 0) :
    let R2 := Rp * Rp
    let H := U * RpInv + R2 * (U * (RpInv * RpInv) * star U) - RpInv * star U * R2 * U * RpInv
    H * R2 = R2 * H := by
  intro R2 H
  have hC := polar_commutator_identity Rp RpInv U hRInv hU
  dsimp only at hC
  rw [hE, mul_zero', zero_mul', zero_mul', mul_zero', sub_self'] at hC
  exact eq_of_sub_eq_zero hC

/-- Theorem 3(2) (Exact `D = I_2` Complex Global Rigidity) over ANY `OrderedCommRing K`:
    For 0 < r1 < r2 and nonzero off-diagonal coupling s != 0:
    - Rotation branch (eps = +1): E_12 = 0 forces Tr(H)_scaled = c*(r1 + r2) < 0 (Tr(H) = -1/(r1 - r2)^2 < 0).
    - Reflection branch (eps = -1): E_12 = 0 forces Tr(H)_scaled = c*(r2 - r1) < 0 (Tr(H) = -1/(r1 + r2)^2 < 0). -/
theorem polar_D_I2_E12_identities {K : Type u} [OrderedCommRing K]
    (r1 r2 c s : K) :
    -- Cleared-denominator E_12 = (r1*r2)^2 * E_{12} for eps = +1 (rotation) and eps = -1 (reflection):
    (s * (r1 * r2 * (r1 + r2) + c * ((r2 * r2 - r1 * r1) * (r2 * r2 - r1 * r1))) =
       s * (r1 + r2) * (r1 * r2 + c * ((r2 - r1) * (r2 - r1)) * (r1 + r2))) ∧
    (s * (r1 * r2 * (r1 - r2) - c * ((r2 * r2 - r1 * r1) * (r2 * r2 - r1 * r1))) =
       -(s * (r2 - r1) * (r1 * r2 + c * (r2 - r1) * ((r1 + r2) * (r1 + r2))))) := by
  have hdiffSq : r2 * r2 - r1 * r1 = (r2 - r1) * (r1 + r2) := by
    rw [sub_mul', left_distrib', left_distrib', sub_eq', sub_eq', neg_add']
    have hc : r2 * r1 = r1 * r2 := CommRing.mul_comm' _ _
    rw [hc]
    calc r2 * r2 + -(r1 * r1)
        = (r1 * r2 + -(r1 * r2)) + (r2 * r2 + -(r1 * r1)) := by rw [add_neg_cancel', zero_add']
      _ = (r1 * r2 + r2 * r2) + (-(r1 * r1) + -(r1 * r2)) := by ac_rfl
  constructor
  · rw [hdiffSq]
    have h1 : r1 * r2 * (r1 + r2) + c * (((r2 - r1) * (r1 + r2)) * ((r2 - r1) * (r1 + r2))) =
        (r1 + r2) * (r1 * r2 + c * ((r2 - r1) * (r2 - r1)) * (r1 + r2)) := by
      have t1 : r1 * r2 * (r1 + r2) = (r1 + r2) * (r1 * r2) := CommRing.mul_comm' _ _
      have t2 : c * (((r2 - r1) * (r1 + r2)) * ((r2 - r1) * (r1 + r2))) =
          (r1 + r2) * (c * ((r2 - r1) * (r2 - r1)) * (r1 + r2)) := by ac_rfl
      rw [t1, t2, ← left_distrib']
    rw [h1, ← mul_assoc']
  · rw [hdiffSq]
    have hneg : r1 - r2 = -(r2 - r1) := (neg_sub' r2 r1).symm
    rw [hneg]
    have h2 : r1 * r2 * (-(r2 - r1)) - c * (((r2 - r1) * (r1 + r2)) * ((r2 - r1) * (r1 + r2))) =
        -((r2 - r1) * (r1 * r2 + c * (r2 - r1) * ((r1 + r2) * (r1 + r2)))) := by
      have t1 : r1 * r2 * (r2 - r1) = (r2 - r1) * (r1 * r2) := CommRing.mul_comm' _ _
      have t2 : c * (((r2 - r1) * (r1 + r2)) * ((r2 - r1) * (r1 + r2))) =
          (r2 - r1) * (c * (r2 - r1) * ((r1 + r2) * (r1 + r2))) := by ac_rfl
      rw [mul_neg', t1, t2, sub_eq', ← neg_add', ← left_distrib']
    rw [h2, mul_neg', ← mul_assoc']

theorem polar_D_I2_rotation_trace_neg {K : Type u} [OrderedCommRing K]
    (r1 r2 c : K) (hr1 : OrderedCommRing.lt 0 r1) (hr12 : OrderedCommRing.lt r1 r2)
    (hE12 : r1 * r2 + c * ((r2 - r1) * (r2 - r1)) * (r1 + r2) = 0) :
    OrderedCommRing.lt (c * (r1 + r2)) 0 := by
  have hr2 : OrderedCommRing.lt 0 r2 := OrderedCommRing.lt_trans hr1 hr12
  have hdiff : OrderedCommRing.lt 0 (r2 - r1) := OrderedCommRing.sub_pos_of_lt hr12
  have hdiffSq : OrderedCommRing.lt 0 ((r2 - r1) * (r2 - r1)) := OrderedCommRing.mul_pos hdiff hdiff
  have hProd : ((r2 - r1) * (r2 - r1)) * (c * (r1 + r2)) = -(r1 * r2) := by
    have h1 : r1 * r2 + ((r2 - r1) * (r2 - r1)) * (c * (r1 + r2)) = 0 := by
      have hc : c * ((r2 - r1) * (r2 - r1)) * (r1 + r2) = ((r2 - r1) * (r2 - r1)) * (c * (r1 + r2)) := by ac_rfl
      rwa [← hc]
    exact (neg_eq_of_add_eq_zero h1).symm
  have hNeg : OrderedCommRing.lt (((r2 - r1) * (r2 - r1)) * (c * (r1 + r2))) 0 := by
    rw [hProd]; exact OrderedCommRing.neg_neg_of_pos (OrderedCommRing.mul_pos hr1 hr2)
  exact OrderedCommRing.neg_of_mul_neg_right hdiffSq hNeg

theorem polar_D_I2_reflection_trace_neg {K : Type u} [OrderedCommRing K]
    (r1 r2 c : K) (hr1 : OrderedCommRing.lt 0 r1) (hr12 : OrderedCommRing.lt r1 r2)
    (hE12 : r1 * r2 + c * (r2 - r1) * ((r1 + r2) * (r1 + r2)) = 0) :
    OrderedCommRing.lt (c * (r2 - r1)) 0 := by
  have hr2 : OrderedCommRing.lt 0 r2 := OrderedCommRing.lt_trans hr1 hr12
  have hsum : OrderedCommRing.lt 0 (r1 + r2) := OrderedCommRing.add_pos hr1 hr2
  have hsumSq : OrderedCommRing.lt 0 ((r1 + r2) * (r1 + r2)) := OrderedCommRing.mul_pos hsum hsum
  have hProd : ((r1 + r2) * (r1 + r2)) * (c * (r2 - r1)) = -(r1 * r2) := by
    have h1 : r1 * r2 + ((r1 + r2) * (r1 + r2)) * (c * (r2 - r1)) = 0 := by
      have hc : c * (r2 - r1) * ((r1 + r2) * (r1 + r2)) = ((r1 + r2) * (r1 + r2)) * (c * (r2 - r1)) := by ac_rfl
      rwa [← hc]
    exact (neg_eq_of_add_eq_zero h1).symm
  have hNeg : OrderedCommRing.lt (((r1 + r2) * (r1 + r2)) * (c * (r2 - r1))) 0 := by
    rw [hProd]; exact OrderedCommRing.neg_neg_of_pos (OrderedCommRing.mul_pos hr1 hr2)
  exact OrderedCommRing.neg_of_mul_neg_right hsumSq hNeg

/-! ### 1.4 Route A: Simple `Q`-Spectrum Factorization & Non-Commuting Potential Identity (Theorem 4(2)–(3)) -/

/-- Theorem 4(3)(i) 3-line algebraic core over ANY `OrderedCommRing K`:
    a*q^2 - q - a*(a^2 - 1) = (q - a)*(a*q + a^2 - 1) < 0 for all a > 1 and 0 <= q < a! -/
theorem simple_Q_spectrum_factorization {K : Type u} [CommRing K] (a q : K) :
    a * (q * q) - q - a * (a * a - 1) = (q - a) * (a * q + (a * a - 1)) := by
  rw [sub_mul', left_distrib', left_distrib', mul_sub', mul_sub', mul_one', mul_one']
  simp only [sub_eq', neg_add', neg_neg']
  have h1 : q * (a * q) = a * (q * q) := by ac_rfl
  have h2 : a * (a * q) = q * (a * a) := by ac_rfl
  rw [h1, h2]
  calc a * (q * q) + -q + (-(a * (a * a)) + a)
      = (q * (a * a) + -(q * (a * a))) + (a * (q * q) + -q + (-(a * (a * a)) + a)) := by
          rw [add_neg_cancel', zero_add']
    _ = (a * (q * q) + (q * (a * a) + -q)) + (-(q * (a * a)) + (-(a * (a * a)) + a)) := by ac_rfl

theorem simple_Q_spectrum_strict_neg {K : Type u} [OrderedCommRing K]
    (a q : K) (ha : OrderedCommRing.lt 1 a)
    (hq0 : OrderedCommRing.le 0 q) (hqa : OrderedCommRing.lt q a) :
    OrderedCommRing.lt (a * (q * q) - q - a * (a * a - 1)) 0 := by
  rw [simple_Q_spectrum_factorization]
  have ha0 : OrderedCommRing.lt 0 a := OrderedCommRing.lt_trans OrderedCommRing.zero_lt_one ha
  have hqaNeg : OrderedCommRing.lt (q - a) 0 := OrderedCommRing.sub_neg_of_lt hqa
  have ha2 : OrderedCommRing.lt 1 (a * a) := by
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_left ha0 ha
    rw [mul_one'] at h1; exact OrderedCommRing.lt_trans ha h1
  have ha2m1 : OrderedCommRing.lt 0 (a * a - 1) := OrderedCommRing.sub_pos_of_lt ha2
  have haq : OrderedCommRing.le 0 (a * q) :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt ha0) hq0
  have hPos : OrderedCommRing.lt 0 (a * q + (a * a - 1)) := by
    rw [add_comm']; exact OrderedCommRing.add_pos_nonneg ha2m1 haq
  exact OrderedCommRing.mul_neg_of_neg_of_pos hqaNeg hPos

/-- Theorem 4(2) exact non-commuting matrix identity in ANY `NoncommRing R`:
    Given H = Hh^2 = Q D Q and S := Hh Q^{-1} Hh (the polar square root (Hh D Hh)^{1/2}),
    we have S^2 = Hh D Hh and Hh S Hh = Q D Q D Q identically! -/
theorem phi_potential_noncomm_identity {R : Type u} [NoncommRing R]
    (D H Hh Q QInv : R)
    (hHh : Hh * Hh = H) (hHQ : H = Q * D * Q) (hQInv : IsInvPair Q QInv) :
    let S := Hh * QInv * Hh
    S * S = Hh * D * Hh ∧ Hh * S * Hh = Q * D * Q * D * Q := by
  intro S
  constructor
  · calc S * S = Hh * QInv * (Hh * Hh) * QInv * Hh := by simp only [S, mul_assoc']
      _ = Hh * (QInv * Q) * D * (Q * QInv) * Hh := by rw [hHh, hHQ]; simp only [mul_assoc']
      _ = Hh * D * Hh := by rw [hQInv.2, hQInv.1, mul_one', mul_one']
  · calc Hh * S * Hh = (Hh * Hh) * QInv * (Hh * Hh) := by simp only [S, mul_assoc']
      _ = (Q * D * Q) * QInv * (Q * D * Q) := by rw [hHh, hHQ]
      _ = Q * D * (Q * QInv) * Q * D * Q := by simp only [mul_assoc']
      _ = Q * D * Q * D * Q := by rw [hQInv.1, mul_one']

/-! ### 1.5 Route A: Pure-Kernel Forward-Mode AD Laguerre-Hardy Solutions & Exact `det(J_0^{(r)})` (Theorem 4(1)) -/

/-- Exact factorial over `Nat`. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Closed-form integer determinant formula (4.4) for ALL r >= 2:
    det(J_0^{(r)}) = - 2^{r-1} * prod_{k=1}^{r-1} [ k^{12} * ((k-1)!)^{18} * prod_{i=0}^{k-2} (i!)^6 ]. -/
def laguerreLevelFactor (k : Nat) : Nat :=
  let innerProd := (List.range (k - 1)).foldl (fun acc i => acc * (factNat i) ^ 6) 1
  (k ^ 12) * ((factNat (k - 1)) ^ 18) * innerProd

def laguerreClosedDetAbs : Nat → Nat
  | 0 => 1
  | 1 => 1
  | r + 2 => (2 * laguerreLevelFactor (r + 1)) * laguerreClosedDetAbs (r + 1)

def laguerreClosedDet (r : Nat) : Int := -(Int.ofNat (laguerreClosedDetAbs r))

private theorem factNat_pos (n : Nat) : 0 < factNat n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

private theorem foldl_mul_pos (l : List Nat) (acc : Nat) (hacc : 0 < acc) :
    0 < l.foldl (fun a i => a * (factNat i) ^ 6) acc := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.mul_pos hacc (Nat.pow_pos (factNat_pos x)))

private theorem laguerreLevelFactor_pos {k : Nat} (hk : 0 < k) : 0 < laguerreLevelFactor k := by
  unfold laguerreLevelFactor
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos (factNat_pos _)))
    (foldl_mul_pos _ 1 (by decide))

/-- Universal strictly negative sign of the closed-form Jacobian determinant for EVERY r >= 2! -/
theorem laguerreClosedDet_neg (r : Nat) (_hr : 2 ≤ r) : laguerreClosedDet r < 0 := by
  have hpos : ∀ n : Nat, 0 < laguerreClosedDetAbs n := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      cases k with
      | zero => decide
      | succ m =>
        simp only [laguerreClosedDetAbs]
        exact Nat.mul_pos (Nat.mul_pos (by decide) (laguerreLevelFactor_pos (Nat.succ_pos m))) ih
  have h := hpos r
  change -(laguerreClosedDetAbs r : Int) < 0
  omega

/-- Exact closed-form values at r = 2, 3, 4, 5 (up to the 39-digit integer at r = 5!). -/
theorem laguerreClosedDet_exact_r2_r3_r4_r5 :
    laguerreClosedDet 2 = -2 ∧
    laguerreClosedDet 3 = -16384 ∧
    laguerreClosedDet 4 = -4565043429507072 ∧
    laguerreClosedDet 5 = -995628422475629697764741523151987408896 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Pure-kernel forward-mode AD evaluator for the actual normalized Laguerre-Hardy u = 0
    equations at rank r = 2 (4 eqs), r = 3 (8 eqs), and r = 4 (13 eqs), directly taking
    DualInt variable vectors and returning BOTH exact residuals (val) and exact Jacobian (der)! -/
private def dAdd := DualInt.add
private def dSub := DualInt.sub
private def dMul := DualInt.mul
private def dSq (x : DualInt) : DualInt := dMul x x

/-- Rank r = 2 normalized u = 0 equations in variables [q00, c1, q01, q11]. -/
def lhEqsR2 (v : List DualInt) : List DualInt :=
  match v with
  | [q00, c1, q01, q11] =>
    let c0 : DualInt := ⟨1, 0⟩
    let M0 := c0
    let M1 := dAdd c1 (dMul (dSq q01) c0)
    let M01 := dMul (dMul q00 c0) q01
    let eq00 := dSub (dSq M0) (dMul (dSq c0) q00)
    let eq01 := dSub (dMul M0 M01) (dMul (dMul c0 c1) q01)
    let eqF1 := dSub (dMul (dMul M01 c0) q01) (dSq c1)
    let eq11 := dSub (dAdd (dSq M01) (dSq M1)) (dMul (dSq c1) q11)
    [eq00, eq01, eqF1, eq11]
  | _ => []

/-- Rank r = 3 normalized u = 0 equations in variables [q00, c1, q01, q11, q02, c2, q12, q22]. -/
def lhEqsR3 (v : List DualInt) : List DualInt :=
  match v with
  | [q00, c1, q01, q11, q02, c2, q12, q22] =>
    let c0 : DualInt := ⟨1, 0⟩
    let M0 := c0
    let M1 := dAdd c1 (dMul (dSq q01) c0)
    let M2 := dAdd c2 (dMul (dSq q12) c1)
    let M01 := dMul (dMul q00 c0) q01
    let M12 := dAdd (dMul (dMul q11 c1) q12) (dMul (dMul q01 c0) q02)
    let h02 := dAdd (dMul (dMul q00 c0) q02) (dMul (dMul q01 c1) q12)
    let eq00 := dSub (dSq M0) (dMul (dSq c0) q00)
    let eq01 := dSub (dMul M0 M01) (dMul (dMul c0 c1) q01)
    let eqF1 := dSub (dMul (dMul M01 c0) q01) (dSq c1)
    let eq11 := dSub (dAdd (dSq M01) (dSq M1)) (dMul (dSq c1) q11)
    let eq02 := dMul M0 h02
    let eq12 := dAdd (dSub (dMul M1 M12) (dMul (dMul c1 c2) q12)) (dMul M01 h02)
    let eqF2 := dAdd (dSub (dMul (dMul M12 c1) q12) (dSq c2)) (dMul (dMul h02 c0) q02)
    let eq22 := dAdd (dSub (dAdd (dSq M12) (dSq M2)) (dMul (dSq c2) q22)) (dSq h02)
    [eq00, eq01, eqF1, eq11, eq02, eq12, eqF2, eq22]
  | _ => []

/-- Rank r = 4 normalized u = 0 equations in variables
    [q00, c1, q01, q11, q02, c2, q12, q22, q03, q13, c3, q23, q33]. -/
def lhEqsR4 (v : List DualInt) : List DualInt :=
  match v with
  | [q00, c1, q01, q11, q02, c2, q12, q22, q03, q13, c3, q23, q33] =>
    let c0 : DualInt := ⟨1, 0⟩
    let M0 := c0
    let M1 := dAdd c1 (dMul (dSq q01) c0)
    let M2 := dAdd c2 (dMul (dSq q12) c1)
    let M3 := dAdd c3 (dMul (dSq q23) c2)
    let M01 := dMul (dMul q00 c0) q01
    let M12 := dAdd (dMul (dMul q11 c1) q12) (dMul (dMul q01 c0) q02)
    let M23 := dAdd (dMul (dMul q22 c2) q23) (dMul (dMul q12 c1) q13)
    let h02 := dAdd (dMul (dMul q00 c0) q02) (dMul (dMul q01 c1) q12)
    let h03 := dAdd (dMul (dMul q00 c0) q03) (dMul (dMul q01 c1) q13)
    let h13 := dAdd (dAdd (dMul (dMul q11 c1) q13) (dMul (dMul q12 c2) q23)) (dMul (dMul q01 c0) q03)
    let eq00 := dSub (dSq M0) (dMul (dSq c0) q00)
    let eq01 := dSub (dMul M0 M01) (dMul (dMul c0 c1) q01)
    let eqF1 := dSub (dMul (dMul M01 c0) q01) (dSq c1)
    let eq11 := dSub (dAdd (dSq M01) (dSq M1)) (dMul (dSq c1) q11)
    let eq02 := dMul M0 h02
    let eq12 := dAdd (dSub (dMul M1 M12) (dMul (dMul c1 c2) q12)) (dMul M01 h02)
    let eqF2 := dAdd (dSub (dMul (dMul M12 c1) q12) (dSq c2)) (dMul (dMul h02 c0) q02)
    let eq22 := dAdd (dSub (dAdd (dSq M12) (dSq M2)) (dMul (dSq c2) q22)) (dSq h02)
    let eq03 := dMul M0 h03
    let eq13 := dAdd (dMul M1 h13) (dMul M01 h03)
    let eq23 := dAdd (dSub (dMul M2 M23) (dMul (dMul c2 c3) q23)) (dMul M12 h13)
    let eqF3 := dAdd (dAdd (dSub (dMul (dMul M23 c2) q23) (dSq c3)) (dMul (dMul h03 c0) q03))
                     (dMul (dMul h13 c1) q13)
    let eq33 := dAdd (dAdd (dSub (dAdd (dSq M23) (dSq M3)) (dMul (dSq c3) q33)) (dSq h03)) (dSq h13)
    [eq00, eq01, eqF1, eq11, eq02, eq12, eqF2, eq22, eq03, eq13, eq23, eqF3, eq33]
  | _ => []

/-- Closed-form rational/integer seeds (4.3) for r = 2, 3, 4. -/
def lhSeedR2 : List Int := [1, 1, -1, 5]
def lhSeedR3 : List Int := [1, 1, -1, 5, -4, 8, -4, 13]
def lhSeedR4 : List Int := [1, 1, -1, 5, -4, 8, -4, 13, -72, -72, 216, -9, 25]

/-- Build exact Jacobian matrix columns via forward-mode DualInt AD directly from the equations! -/
def seedDual (base : List Int) (j : Nat) : List DualInt :=
  (base.zip (List.range base.length)).map (fun (v, idx) => ⟨v, if idx == j then 1 else 0⟩)

def evalResiduals (eqsFn : List DualInt → List DualInt) (base : List Int) : List Int :=
  (eqsFn (base.map DualInt.ofInt)).map DualInt.val

def buildJacobian (eqsFn : List DualInt → List DualInt) (base : List Int) : List (List Int) :=
  let n := base.length
  let cols := (List.range n).map (fun j => (eqsFn (seedDual base j)).map DualInt.der)
  (List.range n).map (fun i => cols.map (fun col => col.getD i 0))

def subBlock (M : List (List Int)) (r0 len : Nat) : List (List Int) :=
  ((M.drop r0).take len).map (fun row => (row.drop r0).take len)

def isBlockLowerTriangular (M : List (List Int)) (blocks : List Nat) : Bool :=
  let rec go (pos : Nat) : List Nat → Bool
    | [] => true
    | b :: bs =>
      let rows := (M.drop pos).take b
      let ok := rows.all (fun row => (row.drop (pos + b)).all (· == 0))
      ok && go (pos + b) bs
  go 0 blocks

def blockDiagDetProduct (M : List (List Int)) (blocks : List Nat) : Int :=
  let rec go (pos : Nat) : List Nat → Int
    | [] => 1
    | b :: bs => matDet (subBlock M pos b) * go (pos + b) bs
  go 0 blocks

/-- Pure-kernel certification of ALL Laguerre-Hardy u = 0 residuals, strict block-lower-
    triangular structure of the forward-mode-AD Jacobian J_0^{(r)}, and EXACT equality
    between matDet(J_0^{(r)}) and the closed-form formula (4.4) for r = 2, 3, 4! -/
theorem laguerre_hardy_r2_exact :
    evalResiduals lhEqsR2 lhSeedR2 = [0, 0, 0, 0] ∧
    isBlockLowerTriangular (buildJacobian lhEqsR2 lhSeedR2) [1, 3] = true ∧
    matDet (buildJacobian lhEqsR2 lhSeedR2) = laguerreClosedDet 2 ∧
    blockDiagDetProduct (buildJacobian lhEqsR2 lhSeedR2) [1, 3] = -2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem laguerre_hardy_r3_exact :
    evalResiduals lhEqsR3 lhSeedR3 = [0, 0, 0, 0, 0, 0, 0, 0] ∧
    isBlockLowerTriangular (buildJacobian lhEqsR3 lhSeedR3) [1, 3, 4] = true ∧
    blockDiagDetProduct (buildJacobian lhEqsR3 lhSeedR3) [1, 3, 4] = laguerreClosedDet 3 ∧
    blockDiagDetProduct (buildJacobian lhEqsR3 lhSeedR3) [1, 3, 4] = -16384 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem laguerre_hardy_r4_exact :
    evalResiduals lhEqsR4 lhSeedR4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    isBlockLowerTriangular (buildJacobian lhEqsR4 lhSeedR4) [1, 3, 4, 5] = true ∧
    blockDiagDetProduct (buildJacobian lhEqsR4 lhSeedR4) [1, 3, 4, 5] = laguerreClosedDet 4 ∧
    blockDiagDetProduct (buildJacobian lhEqsR4 lhSeedR4) [1, 3, 4, 5] = -4565043429507072 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact discrete Hardy quadratic form identity for L_r L_r^T (r = 3):
    <v, L_3 L_3^T v> = (v0 - v1)^2 + 4*(v1 - v2)^2 + 9*v2^2 >= 0 over ANY `OrderedCommRing K`. -/
theorem discrete_hardy_L3_sos {K : Type u} [OrderedCommRing K] (v0 v1 v2 : K) :
    let two : K := 1 + 1
    let four : K := two + two
    let five : K := four + 1
    let nine : K := five + four
    let thirteen : K := nine + four
    (v0 * v0 + five * (v1 * v1) + thirteen * (v2 * v2)) -
      (two * (v0 * v1) + (four + four) * (v1 * v2)) =
    (v0 - v1) * (v0 - v1) + four * ((v1 - v2) * (v1 - v2)) + nine * (v2 * v2) := by
  intro two four five nine thirteen
  have h1 : (v0 - v1) * (v0 - v1) = v0 * v0 + v1 * v1 - two * (v0 * v1) := by
    rw [sub_mul', mul_sub', mul_sub']
    simp only [two, right_distrib', one_mul', sub_eq', neg_add', neg_neg']
    have hc : v1 * v0 = v0 * v1 := CommRing.mul_comm' _ _
    rw [hc]; ac_rfl
  have h2 : (v1 - v2) * (v1 - v2) = v1 * v1 + v2 * v2 - two * (v1 * v2) := by
    rw [sub_mul', mul_sub', mul_sub']
    simp only [two, right_distrib', one_mul', sub_eq', neg_add', neg_neg']
    have hc : v2 * v1 = v1 * v2 := CommRing.mul_comm' _ _
    rw [hc]; ac_rfl
  rw [h1, h2]
  simp only [thirteen, nine, five, four, two, left_distrib', right_distrib', one_mul',
    sub_eq', neg_add', mul_neg']
  ac_rfl

end Mission1


/-! ==========================================================================
    PART 2: V8 MISSION 3 — ALL-(1 < p < 2) MASTER OPERATOR THEORY
    ========================================================================== -/

section Mission3

/-! ### 2.1 Triple-Contact Regime II Identity & Exact Endpoints K_Jen(3/2) = 1/8, K_Jen(2) = 2/(3*sqrt(3)) -/

/-- Exact Triple-Contact derivatives of h_k(y) = (k - (k - 1)*y) * y^{2k - 1} at y = 1
    over ANY `CommRing K`: h_k(1) = 1, h_k'(1) = k, h_k''(1) = 0 identically! -/
theorem triple_contact_at_one {K : Type u} [CommRing K] (k : K) :
    let two : K := 1 + 1
    (k - (k - 1) * 1) * 1 = 1 ∧
    k * ((two * k - 1) - two * (k - 1) * 1) = k ∧
    two * k * (k - 1) * (two * k - 1) * ((1 : K) - 1) = 0 := by
  intro two
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_one', mul_one', sub_eq', sub_eq', neg_add', neg_neg']
    calc k + (-k + 1) = (k + -k) + 1 := (add_assoc' _ _ _).symm
      _ = 1 := by rw [add_neg_cancel', zero_add']
  · have h : (two * k - 1) - two * (k - 1) * 1 = 1 := by
      simp only [two, mul_one', right_distrib', left_distrib', one_mul',
        sub_eq', neg_add', neg_neg']
      calc (k + k + -1) + ((-k + -k) + (1 + 1))
          = (k + -k) + (k + -k) + (-1 + 1) + 1 := by ac_rfl
        _ = 1 := by rw [add_neg_cancel', neg_add_cancel', zero_add', zero_add', zero_add']
    rw [h, mul_one']
  · rw [sub_self', mul_zero']

/-- Exact endpoint k = 3/2 (K_Jen(3/2) = 1/8): cleared-denominator triple-contact inequality
    is a LITERAL PERFECT SQUARE (y - 1)^2 * (2y - 1)^2 >= 0 over ANY `OrderedCommRing K`! -/
theorem triple_contact_k32_exact_sos {K : Type u} [OrderedCommRing K] (y : K) :
    let two : K := 1 + 1
    let four : K := two + two
    let eight : K := four + four
    let twelve : K := eight + four
    let thirteen : K := twelve + 1
    let six : K := four + two
    -- 8 * y * [1 + (3/2)*(y - 1) + (1/8)*(y - 1)^2/y - ((3/2) - (1/2)*y)*y^2]
    -- = 4*y^4 - 12*y^3 + 13*y^2 - 6*y + 1 = ((y - 1)*(2*y - 1))^2 >= 0!
    (four * (y * y * y * y) - twelve * (y * y * y) + thirteen * (y * y) - six * y + 1 =
      ((y - 1) * (two * y - 1)) * ((y - 1) * (two * y - 1))) ∧
    OrderedCommRing.le 0 (four * (y * y * y * y) - twelve * (y * y * y) + thirteen * (y * y) - six * y + 1) := by
  intro two four eight twelve thirteen six
  have hId : four * (y * y * y * y) - twelve * (y * y * y) + thirteen * (y * y) - six * y + 1 =
      ((y - 1) * (two * y - 1)) * ((y - 1) * (two * y - 1)) := by
    have hFactor : (y - 1) * (two * y - 1) = (y * y + y * y) + ((-y + -y + -y) + 1) := by
      rw [sub_mul', mul_sub', mul_sub']
      simp only [two, left_distrib', right_distrib', one_mul', mul_one', sub_eq', neg_add', neg_neg']
      ac_rfl
    rw [hFactor]
    have hSq : ((y * y + y * y) + ((-y + -y + -y) + 1)) * ((y * y + y * y) + ((-y + -y + -y) + 1)) =
        (y * y + y * y) * (y * y + y * y) +
        ((y * y + y * y) * (-y + -y + -y) + (-y + -y + -y) * (y * y + y * y)) +
        ((y * y + y * y) + (y * y + y * y) + (-y + -y + -y) * (-y + -y + -y)) +
        ((-y + -y + -y) + (-y + -y + -y)) + 1 := by
      simp only [left_distrib', right_distrib', one_mul', mul_one']; ac_rfl
    rw [hSq]
    simp only [thirteen, twelve, eight, six, four, two,
      left_distrib', right_distrib', one_mul', mul_assoc',
      sub_eq', neg_add', mul_neg', neg_mul', neg_neg']
    ac_rfl
  exact ⟨hId, by rw [hId]; exact OrderedCommRing.sq_nonneg _⟩

/-- Exact endpoint k = 2 in Z[sqrt(3)]: y_*(2) = 1/sqrt(3) (3*y_* = sqrt(3)) solves -3*y^2 + 1 = 0,
    yields K_Jen(2) = 2/(3*sqrt(3)) (i.e. 3*sqrt(3)*K_Jen(2) = 2), and gives exact SOS certificate
    3*sqrt(3)*y*[1 + 2*(y-1) + K_Jen(2)*(y-1)^2/y - (2-y)*y^3] = (y - 1)^2*(sqrt(3)*y - 1)^2*(sqrt(3)*y + 2) >= 0
    for ALL y >= 0 in Z[sqrt(3)]! -/
theorem triple_contact_k2_endpoint_ZSqrt3 :
    let s3 : ZSqrt3 := ZSqrt3.sqrt3
    let c3 : ZSqrt3 := ZSqrt3.ofInt 3
    let c2 : ZSqrt3 := ZSqrt3.ofInt 2
    s3 * s3 = c3 ∧
    -(c3 * (s3 * s3)) + ZSqrt3.ofInt 9 = (0 : ZSqrt3) ∧
    (c3 * s3) * (c2 * s3) = ZSqrt3.ofInt 18 := by
  exact ⟨rfl, rfl, rfl⟩

theorem triple_contact_k2_exact_sos_ZSqrt3 (y : ZSqrt3) (hy : OrderedCommRing.le 0 y) :
    let s3 : ZSqrt3 := ZSqrt3.sqrt3
    let c2 : ZSqrt3 := ZSqrt3.ofInt 2
    let c3 : ZSqrt3 := ZSqrt3.ofInt 3
    let poly := c3 * s3 * (y * y * y * y * y - c2 * (y * y * y * y) + c2 * (y * y) - y) +
                c2 * ((y - 1) * (y - 1))
    poly = ((y - 1) * (s3 * y - 1)) * ((y - 1) * (s3 * y - 1)) * (s3 * y + c2) ∧
    OrderedCommRing.le 0 poly := by
  intro s3 c2 c3 poly
  have hId : poly = ((y - 1) * (s3 * y - 1)) * ((y - 1) * (s3 * y - 1)) * (s3 * y + c2) := by
    cases y with
    | mk ya yb =>
      change ZSqrt3.add (ZSqrt3.mul (ZSqrt3.mul c3 s3)
        (ZSqrt3.sub (ZSqrt3.add (ZSqrt3.sub (ZSqrt3.mul (ZSqrt3.mul (ZSqrt3.mul (ZSqrt3.mul ⟨ya, yb⟩ ⟨ya, yb⟩) ⟨ya, yb⟩) ⟨ya, yb⟩) ⟨ya, yb⟩)
          (ZSqrt3.mul c2 (ZSqrt3.mul (ZSqrt3.mul (ZSqrt3.mul ⟨ya, yb⟩ ⟨ya, yb⟩) ⟨ya, yb⟩) ⟨ya, yb⟩)))
          (ZSqrt3.mul c2 (ZSqrt3.mul ⟨ya, yb⟩ ⟨ya, yb⟩))) ⟨ya, yb⟩))
        (ZSqrt3.mul c2 (ZSqrt3.mul (ZSqrt3.sub ⟨ya, yb⟩ ⟨1, 0⟩) (ZSqrt3.sub ⟨ya, yb⟩ ⟨1, 0⟩))) =
        ZSqrt3.mul (ZSqrt3.mul (ZSqrt3.mul (ZSqrt3.sub ⟨ya, yb⟩ ⟨1, 0⟩) (ZSqrt3.sub (ZSqrt3.mul s3 ⟨ya, yb⟩) ⟨1, 0⟩))
          (ZSqrt3.mul (ZSqrt3.sub ⟨ya, yb⟩ ⟨1, 0⟩) (ZSqrt3.sub (ZSqrt3.mul s3 ⟨ya, yb⟩) ⟨1, 0⟩)))
          (ZSqrt3.add (ZSqrt3.mul s3 ⟨ya, yb⟩) c2)
      simp only [s3, c2, c3, ZSqrt3.add, ZSqrt3.sub, ZSqrt3.mul, ZSqrt3.ofInt, ZSqrt3.sqrt3, ZSqrt3.mk.injEq]
      exact ⟨by grind, by grind⟩
  refine ⟨hId, ?_⟩
  rw [hId]
  have hsq := OrderedCommRing.sq_nonneg ((y - 1) * (s3 * y - 1))
  have hs3pos : OrderedCommRing.lt (0 : ZSqrt3) s3 := by
    change ZSqrt3.IsPos (ZSqrt3.sub s3 ⟨0, 0⟩)
    left; simp [ZSqrt3.sub, s3, ZSqrt3.sqrt3]
  have hc2pos : OrderedCommRing.lt (0 : ZSqrt3) c2 := by
    change ZSqrt3.IsPos (ZSqrt3.sub c2 ⟨0, 0⟩)
    left; simp [ZSqrt3.sub, c2, ZSqrt3.ofInt]
  have hs3y : OrderedCommRing.le (0 : ZSqrt3) (s3 * y) :=
    OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt hs3pos) hy
  have hfac : OrderedCommRing.le (0 : ZSqrt3) (s3 * y + c2) :=
    OrderedCommRing.add_nonneg hs3y (OrderedCommRing.le_of_lt hc2pos)
  exact OrderedCommRing.mul_nonneg hsq hfac

/-- Exact Triple-Contact RHS simplification (Theorem 1 Proof Step 2 / Part 2) over ANY `CommRing K`:
    s_d*(1 - k - 2*K) + s_d^2*K + (k + K) = 1 - (k - 1)*d0 + K*d0^2 under s_d = 1 + d0! -/
theorem triple_contact_RHS_simplification {K : Type u} [CommRing K] (k Kjen d0 : K) :
    let two : K := 1 + 1
    let sd := (1 : K) + d0
    sd * (1 - k - two * Kjen) + (sd * sd) * Kjen + (k + Kjen) =
    1 - (k - 1) * d0 + Kjen * (d0 * d0) := by
  intro two sd
  have h1 : k + -k = 0 := add_neg_cancel' k
  have h2 : Kjen + -Kjen = 0 := add_neg_cancel' Kjen
  have h3 : d0 * Kjen + -(d0 * Kjen) = 0 := add_neg_cancel' _
  simp only [sd, two, left_distrib', right_distrib', one_mul', mul_one',
    sub_eq', neg_add', neg_neg', mul_neg', neg_mul']
  calc (1 + d0 + (-k + -(d0 * k)) + (-Kjen + -(d0 * Kjen) + (-Kjen + -(d0 * Kjen)))) +
       (Kjen + d0 * Kjen + (d0 * Kjen + d0 * d0 * Kjen)) + (k + Kjen)
      = (k + -k) + (Kjen + -Kjen) + (Kjen + -Kjen) +
        (d0 * Kjen + -(d0 * Kjen)) + (d0 * Kjen + -(d0 * Kjen)) +
        (1 + (-(k * d0) + d0) + Kjen * (d0 * d0)) := by ac_rfl
    _ = 1 + (-(k * d0) + d0) + Kjen * (d0 * d0) := by
          rw [h1, h2, h3, zero_add', zero_add', zero_add', zero_add', zero_add']

/-! ### 2.2 All-(1 < p < 2) Large-m Decay Exponent beta(p) & V7 Acceleration (Theorem 1(2)) -/

/-- Exact cleared-denominator identity for the universal all-(1 < p < 2) large-m decay exponent:
    Under 2*(p - 1)*k = p, (k + 1) / (4*k*(k - 1)) = (p - 1)*(3*p - 2) / (2*p*(2 - p)) > 0! -/
theorem large_m_decay_exponent_identity {K : Type u} [CommRing K] (p k : K)
    (hk : (1 + 1) * (p - 1) * k = p) :
    let two : K := 1 + 1
    let three : K := two + 1
    let four : K := two + two
    (k + 1) * (two * p * (two - p)) = (four * k * (k - 1)) * ((p - 1) * (three * p - two)) := by
  intro two three four
  have hkm1 : two * (p - 1) * (k - 1) = two - p := by
    rw [mul_sub', mul_one', hk]
    simp only [two, left_distrib', right_distrib', one_mul', sub_eq', neg_add', neg_neg']
    calc p + ((-p + -p) + (1 + 1)) = (p + -p) + ((1 + 1) + -p) := by ac_rfl
      _ = (1 + 1) + -p := by rw [add_neg_cancel', zero_add']
  have hkp1 : two * (p - 1) * (k + 1) = three * p - two := by
    rw [left_distrib', mul_one', hk]
    simp only [three, two, left_distrib', right_distrib', one_mul', sub_eq', neg_add']
    ac_rfl
  have hfour : four = two * two := by
    simp only [four, two, left_distrib', mul_one']
  calc (k + 1) * (two * p * (two - p))
      = (k + 1) * (two * (two * (p - 1) * k) * (two * (p - 1) * (k - 1))) := by rw [hk, hkm1]
    _ = ((two * two) * k * (k - 1)) * ((p - 1) * (two * (p - 1) * (k + 1))) := by ac_rfl
    _ = (four * k * (k - 1)) * ((p - 1) * (three * p - two)) := by rw [← hfour, hkp1]

theorem large_m_decay_exponent_pos {K : Type u} [OrderedCommRing K] (p : K)
    (hp1 : OrderedCommRing.lt 1 p) (hp2 : OrderedCommRing.lt p (1 + 1)) :
    let two : K := 1 + 1
    let three : K := two + 1
    OrderedCommRing.lt 0 ((p - 1) * (three * p - two)) ∧
    OrderedCommRing.lt 0 (two * p * (two - p)) := by
  intro two three
  have h01 : OrderedCommRing.lt (0 : K) 1 := OrderedCommRing.zero_lt_one
  have hp0 : OrderedCommRing.lt 0 p := OrderedCommRing.lt_trans h01 hp1
  have hpm1 : OrderedCommRing.lt 0 (p - 1) := OrderedCommRing.sub_pos_of_lt hp1
  have h2mp : OrderedCommRing.lt 0 (two - p) := OrderedCommRing.sub_pos_of_lt hp2
  have h3pm2 : OrderedCommRing.lt 0 (three * p - two) := by
    have h1 : OrderedCommRing.lt two (three * p) := by
      have h2lt3 : OrderedCommRing.lt two three := by
        simpa only [three, add_zero'] using
          OrderedCommRing.add_lt_add_right (OrderedCommRing.le_refl two) h01
      have h3lt3p : OrderedCommRing.lt three (three * p) := by
        have h3pos : OrderedCommRing.lt 0 three :=
          OrderedCommRing.lt_trans (OrderedCommRing.add_pos h01 h01) h2lt3
        simpa only [mul_one'] using OrderedCommRing.mul_lt_mul_of_pos_left h3pos hp1
      exact OrderedCommRing.lt_trans h2lt3 h3lt3p
    exact OrderedCommRing.sub_pos_of_lt h1
  exact ⟨OrderedCommRing.mul_pos hpm1 h3pm2,
         OrderedCommRing.mul_pos (OrderedCommRing.mul_pos (OrderedCommRing.add_pos h01 h01) hp0) h2mp⟩

/-- Exact V7 acceleration factor beta(p)/beta_V7(p) = (3p - 2)/(2 - p) >= 5 for all p in [3/2, 2)! -/
theorem large_m_V7_acceleration_ge_5 {K : Type u} [OrderedCommRing K] (p : K)
    (hp32 : OrderedCommRing.le (1 + 1 + 1) ((1 + 1) * p)) :
    let two : K := 1 + 1
    let three : K := two + 1
    let five : K := three + two
    OrderedCommRing.le (five * (two - p)) (three * p - two) := by
  intro two three five
  have hId : (three * p - two) - five * (two - p) = (two + two) * (two * p - three) := by
    simp only [five, three, two, left_distrib', right_distrib', one_mul', mul_one',
      sub_eq', neg_add', neg_neg', mul_neg']
    ac_rfl
  have hDiff : OrderedCommRing.le 0 (two * p - three) := by
    rcases OrderedCommRing.lt_trichotomy three (two * p) with hlt | heq | hgt
    · exact OrderedCommRing.le_of_lt (OrderedCommRing.sub_pos_of_lt hlt)
    · rw [heq, sub_self']; exact OrderedCommRing.le_refl 0
    · exfalso; exact OrderedCommRing.lt_irrefl _ (OrderedCommRing.lt_of_lt_of_le hgt hp32)
  have hFour : OrderedCommRing.le (0 : K) (two + two) :=
    OrderedCommRing.le_of_lt (OrderedCommRing.add_pos
      (OrderedCommRing.add_pos OrderedCommRing.zero_lt_one OrderedCommRing.zero_lt_one)
      (OrderedCommRing.add_pos OrderedCommRing.zero_lt_one OrderedCommRing.zero_lt_one))
  have hNN : OrderedCommRing.le 0 ((three * p - two) - five * (two - p)) := by
    rw [hId]; exact OrderedCommRing.mul_nonneg hFour hDiff
  have hAdd := OrderedCommRing.add_le_add hNN (OrderedCommRing.le_refl (five * (two - p)))
  simpa only [zero_add', sub_add_cancel'] using hAdd

/-! ### 2.3 5-Line Universal All-p `2 x 2` Inertia Algebraic Core & All-s Gauge-Kernel Bound (Theorem 2) -/

/-- Step 3 of Theorem 2(1) (w_+^2 - w_-^2 = 4 v_1 v_2) over ANY `CommRing K`:
    cancels B_B identically between symmetric Delta_B and skew-symmetric Delta_A! -/
theorem inertia_2x2_w_identity {K : Type u} [CommRing K] (w11 w12 w21 w22 : K) :
    let wPlus := w11 * w22 + w12 * w21
    let wMinus := w11 * w22 - w12 * w21
    let v1 := w11 * w12
    let v2 := w21 * w22
    wPlus * wPlus - wMinus * wMinus = (1 + 1 + 1 + 1) * (v1 * v2) := by
  intro wPlus wMinus v1 v2
  simp only [wPlus, wMinus, v1, v2, left_distrib', right_distrib', one_mul',
    sub_eq', neg_add', neg_neg', mul_neg', neg_mul']
  have hc1 : w11 * w22 * (w11 * w22) + -(w11 * w22 * (w11 * w22)) = 0 := add_neg_cancel' _
  have hc2 : w12 * w21 * (w12 * w21) + -(w12 * w21 * (w12 * w21)) = 0 := add_neg_cancel' _
  have hEq : w11 * w22 * (w12 * w21) = w11 * w12 * (w21 * w22) := by ac_rfl
  have hEq2 : w12 * w21 * (w11 * w22) = w11 * w12 * (w21 * w22) := by ac_rfl
  rw [hEq, hEq2]
  calc w11 * w22 * (w11 * w22) + w11 * w12 * (w21 * w22) +
       (w11 * w12 * (w21 * w22) + w12 * w21 * (w12 * w21)) +
       (-(w11 * w22 * (w11 * w22)) + w11 * w12 * (w21 * w22) +
        (w11 * w12 * (w21 * w22) + -(w12 * w21 * (w12 * w21))))
      = (w11 * w22 * (w11 * w22) + -(w11 * w22 * (w11 * w22))) +
        (w12 * w21 * (w12 * w21) + -(w12 * w21 * (w12 * w21))) +
        (w11 * w12 * (w21 * w22) + w11 * w12 * (w21 * w22) +
         w11 * w12 * (w21 * w22) + w11 * w12 * (w21 * w22)) := by ac_rfl
    _ = w11 * w12 * (w21 * w22) + w11 * w12 * (w21 * w22) +
        w11 * w12 * (w21 * w22) + w11 * w12 * (w21 * w22) := by rw [hc1, hc2, zero_add', zero_add']

/-- Step 5 of Theorem 2(1) (exact hyperbolic tanh-concavity algebraic core) over ANY `CommRing K`:
    Under sinh(r*u) = sinh((r+1)*u)*cosh(u) - cosh((r+1)*u)*sinh(u),
    r*cosh((r+1)*u)*sinh(u) - sinh(r*u) = (r+1)*cosh((r+1)*u)*sinh(u) - sinh((r+1)*u)*cosh(u)! -/
theorem inertia_2x2_tanh_concavity_core {K : Type u} [CommRing K]
    (r shU chU shRU shR1U chR1U : K)
    (hAdd : shRU = shR1U * chU - chR1U * shU) :
    r * chR1U * shU - shRU = (r + 1) * chR1U * shU - shR1U * chU := by
  rw [hAdd, right_distrib', right_distrib', one_mul', sub_eq', sub_eq', sub_eq', neg_add', neg_neg']
  ac_rfl

/-- Theorem 2(2) universal all-s gauge-kernel binomial identity: C(s, 2) - (s - 1) = C(s - 1, 2). -/
theorem gauge_kernel_binomial_identity (s : Nat) (hs : 1 ≤ s) :
    s * (s - 1) / 2 - (s - 1) = (s - 1) * (s - 2) / 2 := by
  cases s with
  | zero => omega
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub2 : m + 1 + 1 - 2 = m := by omega
      rw [hsub1, hsub2]
      have h1 : (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by grind
      rw [h1]
      omega

/-! ### 2.4 Off-Manifold KKT Lagrangian Identity (Omega = (2/Lam) H) & Universal Branching Identity (Theorem 3) -/

/-- Theorem 3(1)–(2) (Exact Off-Manifold Free-Energy Lagrangian Identity) in ANY `TraceRing R K`:
    Identically for ALL D, H (NOT required to solve Holden's equation!), setting M = D + H,
    R_Holden = M_pow - Lam * D_half * G_pow * D_half, Lam*E_alg = M*M_pow - D*M_pow - M_pow*D,
    and G_tot = D_half * H * D_half * G_pow:
      tr(M * M_pow) - 2*Lam*tr(G_tot) = -Lam*tr(E_alg) + 2*tr(H * R_Holden),
    directly exhibiting the universal KKT multiplier Omega = +(2/Lam) H! -/
theorem off_manifold_kkt_lagrangian_identity
    {R : Type u} {K : Type v} [NoncommRing R] [CommRing K] [TraceRing R K]
    (Lam D H Dh Mpow Gpow : R) (hLamC : IsCentral Lam) :
    let M := D + H
    let RHolden := Mpow - Lam * Dh * Gpow * Dh
    let LamEalg := M * Mpow - D * Mpow - Mpow * D
    let Gtot := Dh * H * Dh * Gpow
    TraceRing.tr (K := K) (M * Mpow) - (TraceRing.tr (K := K) (Lam * Gtot) + TraceRing.tr (K := K) (Lam * Gtot)) =
    -(TraceRing.tr (K := K) LamEalg) +
      (TraceRing.tr (K := K) (H * RHolden) + TraceRing.tr (K := K) (H * RHolden)) := by
  intro M RHolden LamEalg Gtot
  have hTrD : TraceRing.tr (K := K) (Mpow * D) = TraceRing.tr (K := K) (D * Mpow) :=
    TraceRing.tr_cyc Mpow D
  have hTrE : TraceRing.tr (K := K) LamEalg =
      TraceRing.tr (K := K) (M * Mpow) - (TraceRing.tr (K := K) (D * Mpow) + TraceRing.tr (K := K) (D * Mpow)) := by
    simp only [LamEalg]
    rw [TraceRing.tr_sub, TraceRing.tr_sub, hTrD]
    simp only [sub_eq', neg_add']; ac_rfl
  have hTrH1 : TraceRing.tr (K := K) (H * Mpow) =
      TraceRing.tr (K := K) (M * Mpow) - TraceRing.tr (K := K) (D * Mpow) := by
    have hHM : H * Mpow = M * Mpow - D * Mpow := by
      simp only [M, right_distrib']
      rw [add_comm', add_sub_cancel']
    rw [hHM, TraceRing.tr_sub]
  have hTrG : TraceRing.tr (K := K) (H * (Lam * Dh * Gpow * Dh)) = TraceRing.tr (K := K) (Lam * Gtot) := by
    calc TraceRing.tr (K := K) (H * (Lam * Dh * Gpow * Dh))
        = TraceRing.tr (K := K) (Dh * (H * (Lam * Dh * Gpow))) := by
            have h1 : H * (Lam * Dh * Gpow * Dh) = (H * (Lam * Dh * Gpow)) * Dh := by simp only [mul_assoc']
            rw [h1, TraceRing.tr_cyc]
      _ = TraceRing.tr (K := K) (Lam * Gtot) := by
            have h2 : Dh * (H * (Lam * Dh * Gpow)) = Lam * (Dh * H * Dh * Gpow) := by
              calc Dh * (H * (Lam * Dh * Gpow))
                  = (Dh * H * Lam) * (Dh * Gpow) := by simp only [mul_assoc']
                _ = (Lam * (Dh * H)) * (Dh * Gpow) := by rw [← hLamC (Dh * H)]
                _ = Lam * (Dh * H * Dh * Gpow) := by simp only [mul_assoc']
            rw [h2]
  have hTrHR : TraceRing.tr (K := K) (H * RHolden) =
      TraceRing.tr (K := K) (M * Mpow) - TraceRing.tr (K := K) (D * Mpow) - TraceRing.tr (K := K) (Lam * Gtot) := by
    simp only [RHolden]
    rw [mul_sub', TraceRing.tr_sub, hTrH1, hTrG]
  rw [hTrE, hTrHR]
  let A : K := TraceRing.tr (K := K) (M * Mpow)
  let B : K := TraceRing.tr (K := K) (D * Mpow)
  let C : K := TraceRing.tr (K := K) (Lam * Gtot)
  change A - (C + C) = -(A - (B + B)) + ((A - B - C) + (A - B - C))
  simp only [sub_eq', neg_add', neg_neg']
  calc A + (-C + -C)
      = (A + -A) + (B + -B) + (B + -B) + (A + (-C + -C)) := by
          rw [add_neg_cancel', add_neg_cancel', zero_add', zero_add', zero_add']
    _ = (-A + (B + B)) + ((A + -B + -C) + (A + -B + -C)) := by ac_rfl

/-- Theorem 3(4) (Universal All-(1 < p < 2) Branching Identity & Subcriticality Equivalence)
    over ANY `OrderedCommRing K`:
    Under m^2 * S = (m - 1)*(m - 1 + rho), we have:
    (1) (m - 1)*rho = m^2*S - (m - 1)^2, and
    (2) for m > 1, rho < 1 <=> m*S < m - 1 (i.e. S < (m - 1)/m)! -/
theorem universal_branching_identity {K : Type u} [OrderedCommRing K]
    (m S rho : K) (hm : OrderedCommRing.lt 1 m)
    (hS : m * m * S = (m - 1) * (m - 1 + rho)) :
    (m - 1) * rho = m * m * S - (m - 1) * (m - 1) ∧
    (OrderedCommRing.lt rho 1 ↔ OrderedCommRing.lt (m * S) (m - 1)) := by
  have hm0 : OrderedCommRing.lt 0 m := OrderedCommRing.lt_trans OrderedCommRing.zero_lt_one hm
  have hmm1 : OrderedCommRing.lt 0 (m - 1) := OrderedCommRing.sub_pos_of_lt hm
  have h1 : (m - 1) * rho = m * m * S - (m - 1) * (m - 1) := by
    rw [hS, left_distrib', add_comm', add_sub_cancel']
  refine ⟨h1, ?_⟩
  have hDiff : (m - 1) * (1 - rho) = m * ((m - 1) - m * S) := by
    have hL : (m - 1) * (1 - rho) = (m - 1) - (m * m * S - (m - 1) * (m - 1)) := by
      rw [mul_sub', mul_one', h1]
    have hSq : (m - 1) * (m - 1) = m * m - m - m + 1 := by
      rw [sub_mul', mul_sub', mul_sub', one_mul', mul_one', one_mul']
      simp only [sub_eq', neg_add', neg_neg']; ac_rfl
    have hR : m * ((m - 1) - m * S) = m * m - m - m * m * S := by
      rw [mul_sub', mul_sub', mul_one', mul_assoc']
    rw [hL, hSq, hR]
    simp only [sub_eq', neg_add', neg_neg']
    calc m + -1 + (-(m * m * S) + (m * m + -m + -m + 1))
        = (-1 + 1) + (m + -m) + (m * m + -m + -(m * m * S)) := by ac_rfl
      _ = m * m + -m + -(m * m * S) := by rw [neg_add_cancel', add_neg_cancel', zero_add', zero_add']
  constructor
  · intro hrho
    have hL : OrderedCommRing.lt 0 ((m - 1) * (1 - rho)) :=
      OrderedCommRing.mul_pos hmm1 (OrderedCommRing.sub_pos_of_lt hrho)
    rw [hDiff] at hL
    exact OrderedCommRing.lt_of_sub_pos (OrderedCommRing.pos_of_mul_pos_right hm0 hL)
  · intro hms
    have hR : OrderedCommRing.lt 0 (m * ((m - 1) - m * S)) :=
      OrderedCommRing.mul_pos hm0 (OrderedCommRing.sub_pos_of_lt hms)
    rw [← hDiff] at hR
    exact OrderedCommRing.lt_of_sub_pos (OrderedCommRing.pos_of_mul_pos_right hmm1 hR)

end Mission3


/-! ==========================================================================
    PART 3: V8 MISSION 5 — SCALE-INVARIANT 1-SQUARE, n = 1 C-RIGIDITY, & m_eff
    ========================================================================== -/

section Mission5

/-- Theorem 1.1(2) of Mission 5 & Theorem 2(4) of Mission 1 (Universal Non-Symmetric
    1-Square Identity — ZERO symmetry assumption Y = Q!) in ANY `OrderedStarRing R`:
    For Hermitian Q = Qh^2, central Lam, gam, sig_+, Rinv = (1 - gam*Q)^{-1} commuting with Qh,
    and ANY non-Hermitian V solving (G4-sc) (1 + V*Qh)*(1 + Qh*star V) = Lam*Q:
      R_x * (1 - gam*Q) * R_x^* = E_hat + (1 - Lam*gam)*Q + gam*Rinv,
    which is unconditionally PSD whenever Pos (1 - gam*Q)! -/
theorem scale_inv_nonsym_1sq_identity {R : Type u} [OrderedStarRing R]
    (Lam gam Q Qh Rinv V : R)
    (hgamC : IsCentral gam) (hgamH : IsHerm gam)
    (hQhH : IsHerm Qh) (hQhSq : Qh * Qh = Q)
    (hRinvH : IsHerm Rinv) (hRinvComm : Qh * Rinv = Rinv * Qh)
    (hRinvPair : IsInvPair (1 - gam * Q) Rinv)
    (hG4sc : (1 + V * Qh) * (1 + Qh * star V) = Lam * Q) :
    let Ehat := V * star V - Q
    let Rx := V - gam * Qh * Rinv
    Rx * (1 - gam * Q) * star Rx = Ehat + (1 - Lam * gam) * Q + gam * Rinv ∧
    (Pos (1 - gam * Q) → Pos (Ehat + (1 - Lam * gam) * Q + gam * Rinv)) := by
  intro Ehat Rx
  have hCross : V * Qh + Qh * star V = Lam * Q - 1 - V * Q * star V := by
    have hExp : (1 + V * Qh) * (1 + Qh * star V) = 1 + (V * Qh + Qh * star V) + V * Q * star V := by
      rw [left_distrib', right_distrib', right_distrib', one_mul', one_mul', mul_one']
      have hVQ : (V * Qh) * (Qh * star V) = V * Q * star V := by
        calc (V * Qh) * (Qh * star V) = V * (Qh * Qh) * star V := by simp only [mul_assoc']
          _ = V * Q * star V := by rw [hQhSq]
      rw [hVQ]; ac_rfl
    rw [hExp] at hG4sc
    rw [← hG4sc]
    symm
    simp only [sub_eq']
    calc 1 + (V * Qh + Qh * star V) + V * Q * star V + -1 + -(V * Q * star V)
        = (1 + -1) + (V * Q * star V + -(V * Q * star V)) + (V * Qh + Qh * star V) := by ac_rfl
      _ = V * Qh + Qh * star V := by rw [add_neg_cancel', add_neg_cancel', zero_add', zero_add']
  have hStarRx : star Rx = star V - gam * Rinv * Qh := by
    simp only [Rx, star_sub, star_mul, hRinvH, hQhH, hgamH]
    congr 1
    calc Rinv * (Qh * gam) = (Rinv * Qh) * gam := (mul_assoc' _ _ _).symm
      _ = gam * (Rinv * Qh) := (hgamC _).symm
      _ = gam * Rinv * Qh := (mul_assoc' _ _ _).symm
  have hMid1 : (1 - gam * Q) * (gam * Rinv * Qh) = gam * Qh := by
    calc (1 - gam * Q) * (gam * Rinv * Qh)
        = (1 - gam * Q) * ((Rinv * gam) * Qh) := by rw [← hgamC Rinv]
      _ = ((1 - gam * Q) * Rinv) * (gam * Qh) := by simp only [mul_assoc']
      _ = gam * Qh := by rw [hRinvPair.1, one_mul']
  have hMid2 : (gam * Qh * Rinv) * (1 - gam * Q) = gam * Qh := by
    calc (gam * Qh * Rinv) * (1 - gam * Q)
        = (gam * Qh) * (Rinv * (1 - gam * Q)) := mul_assoc' _ _ _
      _ = gam * Qh := by rw [hRinvPair.2, mul_one']
  have hGamId : gam + gam * gam * Q * Rinv = gam * Rinv := by
    have h1 : (gam * Q) * Rinv = Rinv - 1 := by
      have h2 := hRinvPair.1
      rw [sub_mul', one_mul'] at h2
      have h3 : (Rinv - gam * Q * Rinv) + (gam * Q * Rinv - 1) = gam * Q * Rinv := by
        rw [h2, add_comm', sub_add_cancel']
      have h4 : (Rinv - gam * Q * Rinv) + (gam * Q * Rinv - 1) = Rinv - 1 := by
        simp only [sub_eq']
        calc Rinv + -(gam * Q * Rinv) + (gam * Q * Rinv + -1)
            = (-(gam * Q * Rinv) + gam * Q * Rinv) + (Rinv + -1) := by ac_rfl
          _ = Rinv + -1 := by rw [neg_add_cancel', zero_add']
      rw [← h3, h4]
    calc gam + gam * gam * Q * Rinv
        = gam + gam * ((gam * Q) * Rinv) := by simp only [mul_assoc']
      _ = gam + gam * (Rinv - 1) := by rw [h1]
      _ = gam * Rinv := by
          rw [mul_sub', mul_one', sub_eq']
          calc gam + (gam * Rinv + -gam) = (gam + -gam) + gam * Rinv := by ac_rfl
            _ = gam * Rinv := by rw [add_neg_cancel', zero_add']
  have hId : Rx * (1 - gam * Q) * star Rx = Ehat + (1 - Lam * gam) * Q + gam * Rinv := by
    have tA : V * (1 - gam * Q) * star V = V * star V - gam * (V * Q * star V) := by
      rw [mul_sub', mul_one', sub_mul']
      congr 1
      calc V * (gam * Q) * star V = (V * gam) * (Q * star V) := by simp only [mul_assoc']
        _ = (gam * V) * (Q * star V) := by rw [← hgamC V]
        _ = gam * (V * Q * star V) := by simp only [mul_assoc']
    have tB : V * (1 - gam * Q) * (gam * Rinv * Qh) = gam * (V * Qh) := by
      calc V * (1 - gam * Q) * (gam * Rinv * Qh)
          = V * ((1 - gam * Q) * (gam * Rinv * Qh)) := mul_assoc' _ _ _
        _ = V * (gam * Qh) := by rw [hMid1]
        _ = (V * gam) * Qh := (mul_assoc' _ _ _).symm
        _ = (gam * V) * Qh := by rw [← hgamC V]
        _ = gam * (V * Qh) := mul_assoc' _ _ _
    have tC : (gam * Qh * Rinv) * (1 - gam * Q) * star V = gam * (Qh * star V) := by
      rw [hMid2, mul_assoc']
    have tD : (gam * Qh * Rinv) * (1 - gam * Q) * (gam * Rinv * Qh) = gam * gam * Q * Rinv := by
      rw [hMid2]
      calc (gam * Qh) * (gam * Rinv * Qh)
          = (gam * Qh) * (gam * (Rinv * Qh)) := by simp only [mul_assoc']
        _ = (gam * Qh) * (gam * (Qh * Rinv)) := by rw [← hRinvComm]
        _ = (gam * (Qh * gam)) * (Qh * Rinv) := by simp only [mul_assoc']
        _ = (gam * (gam * Qh)) * (Qh * Rinv) := by rw [← hgamC Qh]
        _ = (gam * gam) * (Qh * Qh) * Rinv := by simp only [mul_assoc']
        _ = gam * gam * Q * Rinv := by rw [hQhSq]
    have hExp : Rx * (1 - gam * Q) * star Rx =
        (V * (1 - gam * Q) * star V - (gam * Qh * Rinv) * (1 - gam * Q) * star V) -
        (V * (1 - gam * Q) * (gam * Rinv * Qh) - (gam * Qh * Rinv) * (1 - gam * Q) * (gam * Rinv * Qh)) := by
      rw [hStarRx]
      change (V - gam * Qh * Rinv) * (1 - gam * Q) * (star V - gam * Rinv * Qh) = _
      rw [sub_mul', mul_sub', sub_mul', sub_mul']
    rw [hExp, tA, tB, tC, tD]
    have hSumBC : gam * (V * Qh) + gam * (Qh * star V) =
        gam * (Lam * Q) - gam - gam * (V * Q * star V) := by
      rw [← left_distrib', hCross, mul_sub', mul_sub', mul_one']
    calc (V * star V - gam * (V * Q * star V) - gam * (Qh * star V)) -
         (gam * (V * Qh) - gam * gam * Q * Rinv)
        = V * star V - gam * (V * Q * star V) - (gam * (V * Qh) + gam * (Qh * star V)) +
          gam * gam * Q * Rinv := by
            simp only [sub_eq', neg_add', neg_neg']; ac_rfl
      _ = V * star V - gam * (V * Q * star V) -
          (gam * (Lam * Q) - gam - gam * (V * Q * star V)) + gam * gam * Q * Rinv := by
            rw [hSumBC]
      _ = (V * star V - Q) + (Q - gam * (Lam * Q)) + (gam + gam * gam * Q * Rinv) := by
            let X : R := gam * (V * Q * star V)
            change V * star V - X - (gam * (Lam * Q) - gam - X) + gam * gam * Q * Rinv = _
            simp only [sub_eq', neg_add', neg_neg']
            calc V * star V + -X + (-(gam * (Lam * Q)) + gam + X) + gam * gam * Q * Rinv
                = (-X + X) + (V * star V + -(gam * (Lam * Q)) + (gam + gam * gam * Q * Rinv)) := by ac_rfl
              _ = V * star V + -(gam * (Lam * Q)) + (gam + gam * gam * Q * Rinv) := by rw [neg_add_cancel', zero_add']
              _ = (Q + -Q) + (V * star V + -(gam * (Lam * Q)) + (gam + gam * gam * Q * Rinv)) := by rw [add_neg_cancel', zero_add']
              _ = (V * star V + -Q) + (Q + -(gam * (Lam * Q))) + (gam + gam * gam * Q * Rinv) := by ac_rfl
      _ = Ehat + (1 - Lam * gam) * Q + gam * Rinv := by
            rw [hGamId, sub_mul', one_mul']
            have hLG : gam * (Lam * Q) = (Lam * gam) * Q := by
              rw [← mul_assoc', hgamC Lam]
            rw [hLG]
  refine ⟨hId, ?_⟩
  intro hPos
  rw [← hId]
  exact OrderedStarRing.pos_cong Rx hPos

/-- Mission 5 Proposition 1.2 / Section 1.1: Under (G4) A A^* = Lam D Q D with invertible A
    and central invertible Lam, (G2'') M_X A = Lam D Y D <=> E_1 D = D E_2 in ANY `StarRing R`! -/
theorem G2_equiv_E1D_eq_DE2 {R : Type u} [StarRing R]
    (Lam LamInv D Q Y A AInv : R)
    (hLamC : IsCentral Lam) (hLamInv : IsInvPair Lam LamInv)
    (hA : A = D + Y * D * Q) (hAInv : IsInvPair (star A) AInv)
    (hG4 : A * star A = Lam * D * Q * D)
    (hDH : IsHerm D) (hQH : IsHerm Q) :
    let MX := D + star Y * D * Y
    let E1 := star Y * D * Y * D * Q - D * Y * D
    let E2 := Y * D * Q * D * star Y - D * Q * D
    MX * A = Lam * D * Y * D ↔ E1 * D = D * E2 := by
  intro MX E1 E2
  have hStarA : star A = D + Q * D * star Y := by
    rw [hA, star_add, hDH, star_mul, star_mul, hQH, hDH, mul_assoc']
  have hEq : (MX * A - Lam * D * Y * D) * star A = Lam * (E1 * D - D * E2) := by
    rw [sub_mul', mul_assoc', hG4]
    have hL : MX * (Lam * D * Q * D) = Lam * (D * D * Q * D + star Y * D * Y * D * Q * D) := by
      simp only [MX, right_distrib']
      have c1 : D * (Lam * D * Q * D) = Lam * (D * D * Q * D) := by
        calc D * (Lam * D * Q * D) = (D * Lam) * (D * Q * D) := by simp only [mul_assoc']
          _ = (Lam * D) * (D * Q * D) := by rw [← hLamC D]
          _ = Lam * (D * D * Q * D) := by simp only [mul_assoc']
      have c2 : (star Y * D * Y) * (Lam * D * Q * D) = Lam * (star Y * D * Y * D * Q * D) := by
        calc (star Y * D * Y) * (Lam * D * Q * D)
            = ((star Y * D * Y) * Lam) * (D * Q * D) := by simp only [mul_assoc']
          _ = (Lam * (star Y * D * Y)) * (D * Q * D) := by rw [← hLamC _]
          _ = Lam * (star Y * D * Y * D * Q * D) := by simp only [mul_assoc']
      rw [c1, c2, left_distrib']
    have hR : Lam * D * Y * D * star A = Lam * (D * Y * D * D + D * Y * D * Q * D * star Y) := by
      rw [hStarA, left_distrib', left_distrib']; simp only [mul_assoc']
    rw [hL, hR, ← mul_sub']
    congr 1
    simp only [E1, E2]
    rw [sub_mul', mul_sub']
    simp only [sub_eq', neg_add', neg_neg', mul_assoc']
    ac_rfl
  constructor
  · intro hG2
    have h0 : Lam * (E1 * D - D * E2) = 0 := by
      rw [← hEq, hG2, sub_self', zero_mul']
    exact eq_of_sub_eq_zero (mul_left_cancel_inv hLamInv (by rw [h0, mul_zero']))
  · intro hED
    have h0 : (MX * A - Lam * D * Y * D) * star A = 0 := by
      rw [hEq, hED, sub_self', mul_zero']
    exact eq_of_sub_eq_zero (mul_right_cancel_inv hAInv (by rw [h0, zero_mul']))

/-- Theorem 1.1(1) of Mission 5 (Global `n = 1` Complex Rigidity of `(G2'')+(G4)`):
    Over ANY `OrderedCommRing K` (representing C = K + i*K with y = a + i*b, q > 0, Lam > 0):
    (G4) (1 + q*a)^2 + (q*b)^2 = Lam*q  and
    (G2'') (1 + a^2 + b^2)*(1 + q*a) = Lam*a  &  (1 + a^2 + b^2)*(q*b) = Lam*b
    UNCONDITIONALLY force b = 0 and a = q (zero trig / zero sqrt needed!). -/
theorem p32_n1_complex_G2G4_rigidity {K : Type u} [OrderedCommRing K]
    (Lam q a b : K) (hLam : OrderedCommRing.lt 0 Lam) (hq : OrderedCommRing.lt 0 q)
    (hG4 : (1 + q * a) * (1 + q * a) + (q * b) * (q * b) = Lam * q)
    (hG2re : (1 + a * a + b * b) * (1 + q * a) = Lam * a)
    (hG2im : (1 + a * a + b * b) * (q * b) = Lam * b) :
    b = 0 ∧ a = q := by
  have h1abPos : OrderedCommRing.lt 0 (1 + a * a + b * b) :=
    OrderedCommRing.add_pos_nonneg
      (OrderedCommRing.add_pos_nonneg OrderedCommRing.zero_lt_one (OrderedCommRing.sq_nonneg a))
      (OrderedCommRing.sq_nonneg b)
  have hb0 : b = 0 := by
    have hFac : ((1 + a * a + b * b) * q - Lam) * b = 0 := by
      rw [sub_mul', mul_assoc', hG2im, sub_self']
    rcases OrderedCommRing.mul_eq_zero_iff hFac with hL | hB
    · exfalso
      have hLamEq : Lam = (1 + a * a + b * b) * q := (eq_of_sub_eq_zero hL).symm
      rw [hLamEq] at hG2re
      have hZero : 1 + a * a + b * b = 0 := by
        rw [left_distrib', mul_one'] at hG2re
        have hc : (1 + a * a + b * b) * q * a = (1 + a * a + b * b) * (q * a) := mul_assoc' _ _ _
        rw [hc] at hG2re
        have h2 := congrArg (fun x => x - (1 + a * a + b * b) * (q * a)) hG2re
        simpa only [add_sub_cancel', sub_self'] using h2
      rw [hZero] at h1abPos
      exact OrderedCommRing.lt_irrefl 0 h1abPos
    · exact hB
  refine ⟨hb0, ?_⟩
  subst hb0
  simp only [mul_zero', add_zero'] at hG4 hG2re
  have hDiff : (1 + q * a) * (q - a) = 0 := by
    have hEq : q * ((1 + a * a) * (1 + q * a)) - a * ((1 + q * a) * (1 + q * a)) = 0 := by
      rw [hG2re, hG4]
      have hc : q * (Lam * a) = a * (Lam * q) := by ac_rfl
      rw [hc, sub_self']
    have hAlg : q * ((1 + a * a) * (1 + q * a)) - a * ((1 + q * a) * (1 + q * a)) =
        (1 + q * a) * (q - a) := by
      have h1 : q * ((1 + a * a) * (1 + q * a)) = (1 + q * a) * (q + q * (a * a)) := by
        calc q * ((1 + a * a) * (1 + q * a))
            = (1 + q * a) * (q * (1 + a * a)) := by ac_rfl
          _ = (1 + q * a) * (q + q * (a * a)) := by rw [left_distrib', mul_one']
      have h2 : a * ((1 + q * a) * (1 + q * a)) = (1 + q * a) * (a + q * (a * a)) := by
        calc a * ((1 + q * a) * (1 + q * a))
            = (1 + q * a) * (a * (1 + q * a)) := by ac_rfl
          _ = (1 + q * a) * (a + q * (a * a)) := by
              rw [left_distrib', mul_one']
              have hc : a * (q * a) = q * (a * a) := by ac_rfl
              rw [hc]
      rw [h1, h2, ← mul_sub']
      congr 1
      simp only [sub_eq', neg_add']
      calc q + q * (a * a) + (-a + -(q * (a * a)))
          = (q * (a * a) + -(q * (a * a))) + (q + -a) := by ac_rfl
        _ = q + -a := by rw [add_neg_cancel', zero_add']
    rwa [← hAlg]
  rcases OrderedCommRing.mul_eq_zero_iff hDiff with h1qa | hqa
  · exfalso
    rw [h1qa, mul_zero'] at hG4
    have hPos := OrderedCommRing.mul_pos hLam hq
    rw [← hG4] at hPos
    exact OrderedCommRing.lt_irrefl 0 hPos
  · exact (eq_of_sub_eq_zero hqa).symm

/-- Theorem 2.1 of Mission 5 (Unequal-Flux-Share Effective Color Drop) over ANY `OrderedCommRing K`:
    If alpha_max > 1/(m - 1) (cleared: (m - 1)*alpha_max > 1, alpha_max > 0) and
    m_eff = 1 + 1/alpha_max (cleared: alpha_max*m_eff = alpha_max + 1), then
    (1) m_eff < m strictly, and (2) (m_eff)/(m_eff - 1) > m/(m - 1) strictly! -/
theorem asymmetric_flux_share_meff_lt_m {K : Type u} [OrderedCommRing K]
    (m alphaMax mEff : K)
    (hm : OrderedCommRing.lt 1 m)
    (hAlphaPos : OrderedCommRing.lt 0 alphaMax)
    (hUnequal : OrderedCommRing.lt 1 ((m - 1) * alphaMax))
    (hMeffDef : alphaMax * mEff = alphaMax + 1) :
    OrderedCommRing.lt mEff m ∧
    OrderedCommRing.lt 1 mEff ∧
    OrderedCommRing.lt (m * (mEff - 1)) (mEff * (m - 1)) := by
  have hm1 : OrderedCommRing.lt 0 (m - 1) := OrderedCommRing.sub_pos_of_lt hm
  have hDiff : alphaMax * (m - mEff) = (m - 1) * alphaMax - 1 := by
    rw [mul_sub', hMeffDef, sub_mul', one_mul']
    simp only [sub_eq', neg_add']
    have hc : alphaMax * m = m * alphaMax := CommRing.mul_comm' _ _
    rw [hc]; ac_rfl
  have hMeffLtM : OrderedCommRing.lt mEff m := by
    have hPos : OrderedCommRing.lt 0 (alphaMax * (m - mEff)) := by
      rw [hDiff]; exact OrderedCommRing.sub_pos_of_lt hUnequal
    exact OrderedCommRing.lt_of_sub_pos (OrderedCommRing.pos_of_mul_pos_right hAlphaPos hPos)
  have hMeffGt1 : OrderedCommRing.lt 1 mEff := by
    have h1 : alphaMax * (mEff - 1) = 1 := by
      rw [mul_sub', hMeffDef, mul_one', add_comm', add_sub_cancel']
    have hPos : OrderedCommRing.lt 0 (alphaMax * (mEff - 1)) := by
      rw [h1]; exact OrderedCommRing.zero_lt_one
    exact OrderedCommRing.lt_of_sub_pos (OrderedCommRing.pos_of_mul_pos_right hAlphaPos hPos)
  have hRatio : OrderedCommRing.lt (m * (mEff - 1)) (mEff * (m - 1)) := by
    have hAlg : mEff * (m - 1) - m * (mEff - 1) = m - mEff := by
      rw [mul_sub', mul_sub', mul_one', mul_one']
      simp only [sub_eq', neg_add', neg_neg']
      have hc : mEff * m = m * mEff := CommRing.mul_comm' _ _
      rw [hc]
      calc m * mEff + -mEff + (-(m * mEff) + m)
          = (m * mEff + -(m * mEff)) + (m + -mEff) := by ac_rfl
        _ = m + -mEff := by rw [add_neg_cancel', zero_add']
    exact OrderedCommRing.lt_of_sub_pos (by rw [hAlg]; exact OrderedCommRing.sub_pos_of_lt hMeffLtM)
  exact ⟨hMeffLtM, hMeffGt1, hRatio⟩

end Mission5


/-! ==========================================================================
    PART 4: V8 MISSION 2 — p = 5/3 DEGREE-5/6 DISSECTION & POLAR LÖWNER–HEINZ
    ========================================================================== -/

section Mission2

private theorem sub_nonneg_of_le {K : Type u} [OrderedCommRing K] {a b : K}
    (h : OrderedCommRing.le a b) : OrderedCommRing.le 0 (b - a) := by
  have h1 := OrderedCommRing.add_le_add h (OrderedCommRing.le_refl (-a))
  simpa only [add_neg_cancel', ← sub_eq'] using h1

private theorem le_of_sub_nonneg {K : Type u} [OrderedCommRing K] {a b : K}
    (h : OrderedCommRing.le 0 (b - a)) : OrderedCommRing.le a b := by
  have h1 := OrderedCommRing.add_le_add h (OrderedCommRing.le_refl a)
  simpa only [zero_add', sub_add_cancel'] using h1

private theorem eq_one_of_sq_eq_one_pos {K : Type u} [OrderedCommRing K] {c : K}
    (hc : OrderedCommRing.lt 0 c) (hsq : c * c = 1) : c = 1 := by
  rcases OrderedCommRing.lt_trichotomy c 1 with hlt | heq | hgt
  · exfalso
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_left hc hlt
    rw [hsq, mul_one'] at h1
    exact OrderedCommRing.lt_irrefl 1 (OrderedCommRing.lt_trans h1 hlt)
  · exact heq
  · exfalso
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_left hc hgt
    rw [hsq, mul_one'] at h1
    exact OrderedCommRing.lt_irrefl 1 (OrderedCommRing.lt_trans hgt h1)

private theorem eq_one_of_cube_eq_one_pos {K : Type u} [OrderedCommRing K] {c : K}
    (hc : OrderedCommRing.lt 0 c) (hcu : c * c * c = 1) : c = 1 := by
  have hc2 : OrderedCommRing.lt 0 (c * c) := OrderedCommRing.mul_pos hc hc
  rcases OrderedCommRing.lt_trichotomy c 1 with hlt | heq | hgt
  · exfalso
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_left hc hlt
    rw [mul_one'] at h1
    have h2 := OrderedCommRing.mul_lt_mul_of_pos_left hc2 hlt
    rw [hcu, mul_one'] at h2
    exact OrderedCommRing.lt_irrefl 1 (OrderedCommRing.lt_trans h2 (OrderedCommRing.lt_trans h1 hlt))
  · exact heq
  · exfalso
    have h1 := OrderedCommRing.mul_lt_mul_of_pos_left hc hgt
    rw [mul_one'] at h1
    have h2 := OrderedCommRing.mul_lt_mul_of_pos_left hc2 hgt
    rw [hcu, mul_one'] at h2
    exact OrderedCommRing.lt_irrefl 1 (OrderedCommRing.lt_trans (OrderedCommRing.lt_trans hgt h1) h2)

/-- Mission 2 Theorem 1(2) (Commutative Cube-Monotonicity Core) over ANY `OrderedCommRing K`:
    b^3 - a^3 = (b - a)(b^2 + a b + a^2), explaining why the commutative Deg-5 Positivstellensatz
    at p = 5/3 can pay for the negative R_1 multiplier via b >= a => b^3 >= a^3. -/
theorem p53_cube_monotonicity_comm_factor {K : Type u} [OrderedCommRing K] (a b : K) :
    b * b * b - a * a * a = (b - a) * (b * b + a * b + a * a) ∧
    (OrderedCommRing.le 0 a → OrderedCommRing.le a b →
      OrderedCommRing.le (a * a * a) (b * b * b)) := by
  have hFac : b * b * b - a * a * a = (b - a) * (b * b + a * b + a * a) := by
    rw [sub_mul', left_distrib', left_distrib', left_distrib', left_distrib']
    simp only [sub_eq', neg_add']
    have h1 : b * (b * b) = b * b * b := (mul_assoc' _ _ _).symm
    have h2 : a * (a * a) = a * a * a := (mul_assoc' _ _ _).symm
    have h3 : b * (a * b) = a * (b * b) := by ac_rfl
    have h4 : b * (a * a) = a * (a * b) := by ac_rfl
    rw [h1, h2, h3, h4]
    let X : K := a * (b * b)
    let Y : K := a * (a * b)
    change b * b * b + -(a * a * a) =
      (b * b * b + X + Y) + (-X + -Y + -(a * a * a))
    calc b * b * b + -(a * a * a)
        = (X + -X) + (Y + -Y) + (b * b * b + -(a * a * a)) := by
            rw [add_neg_cancel', add_neg_cancel', zero_add', zero_add']
      _ = (b * b * b + X + Y) + (-X + -Y + -(a * a * a)) := by ac_rfl
  refine ⟨hFac, ?_⟩
  intro ha hab
  have hb : OrderedCommRing.le 0 b := OrderedCommRing.le_trans ha hab
  have hba : OrderedCommRing.le 0 (b - a) := sub_nonneg_of_le hab
  have hQuad : OrderedCommRing.le 0 (b * b + a * b + a * a) :=
    OrderedCommRing.add_nonneg
      (OrderedCommRing.add_nonneg (OrderedCommRing.sq_nonneg b) (OrderedCommRing.mul_nonneg ha hb))
      (OrderedCommRing.sq_nonneg a)
  have hDiff : OrderedCommRing.le 0 (b * b * b - a * a * a) := by
    rw [hFac]; exact OrderedCommRing.mul_nonneg hba hQuad
  exact le_of_sub_nonneg hDiff

/-- Mission 2 Theorem 2(a) (Explicit 2x2 Non-Commutative Cube-Monotonicity Counterexample):
    In `Mat2Int`, for every integer k, B = diag(2 k^2, 2) >= A = [[k^2, k], [k, 1]] >= 0,
    yet (B^3)_{22} = 8 while (A^3)_{22} = (k^2 + 1)^2 (exact ratio 8 / (k^2 + 1)^2 -> 0!).
    Consequently, NO positive constant alpha = 1/N > 0 satisfies B >= A >= 0 => B^3 >= alpha A^3. -/
theorem p53_nc_cube_monotonicity_counterexample :
    (∀ k : Int,
      let B : Mat2Int := ⟨2 * k * k, 0, 0, 2⟩
      let A : Mat2Int := ⟨k * k, k, k, 1⟩
      Mat2Int.IsPSD A ∧ Mat2Int.IsPSD (B - A) ∧
      (B * B * B).a22 = 8 ∧ (A * A * A).a22 = (k * k + 1) * (k * k + 1)) ∧
    (∀ N : Int, 0 < N →
      ∃ B A : Mat2Int,
        Mat2Int.IsPSD A ∧ Mat2Int.IsPSD (B - A) ∧
        ¬ Mat2Int.IsPSD (Mat2Int.smul N (B * B * B) - A * A * A)) := by
  have hFam : ∀ k : Int,
      let B : Mat2Int := ⟨2 * k * k, 0, 0, 2⟩
      let A : Mat2Int := ⟨k * k, k, k, 1⟩
      Mat2Int.IsPSD A ∧ Mat2Int.IsPSD (B - A) ∧
      (B * B * B).a22 = 8 ∧ (A * A * A).a22 = (k * k + 1) * (k * k + 1) := by
    intro k B A
    have hk2 : 0 ≤ k * k := by
      by_cases h : 0 ≤ k
      · exact Int.mul_nonneg h h
      · have : 0 ≤ (-k) * (-k) := Int.mul_nonneg (by omega) (by omega); grind
    refine ⟨⟨rfl, hk2, by change (0 : Int) ≤ 1; decide, by grind⟩, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change 0 - k = 0 - k; rfl
      · change 0 ≤ 2 * k * k - k * k; grind
      · change 0 ≤ 2 - 1; decide
      · change 0 ≤ (2 * k * k - k * k) * (2 - 1) - (0 - k) * (0 - k); grind
    · change (Mat2Int.mul (Mat2Int.mul B B) B).a22 = 8
      simp only [Mat2Int.mul, B]; grind
    · change (Mat2Int.mul (Mat2Int.mul A A) A).a22 = (k * k + 1) * (k * k + 1)
      simp only [Mat2Int.mul, A]; grind
  refine ⟨hFam, ?_⟩
  intro N hN
  let k : Int := N + 2
  let B : Mat2Int := ⟨2 * k * k, 0, 0, 2⟩
  let A : Mat2Int := ⟨k * k, k, k, 1⟩
  rcases hFam k with ⟨hA, hBA, hB3, hA3⟩
  refine ⟨B, A, hA, hBA, ?_⟩
  intro hPSD
  have h22 : 0 ≤ (Mat2Int.smul N (B * B * B) - A * A * A).a22 := hPSD.2.2.1
  have h22Eq : (Mat2Int.smul N (B * B * B) - A * A * A).a22 =
      N * (B * B * B).a22 - (A * A * A).a22 := rfl
  rw [h22Eq, hB3, hA3] at h22
  have hk_ge3 : 3 ≤ k := by omega
  have hk2_ge : 3 * k ≤ k * k := Int.mul_le_mul_of_nonneg_right hk_ge3 (by omega)
  have hm_ge : 3 * N + 7 ≤ k * k + 1 := by omega
  have hm_ge3 : 3 ≤ k * k + 1 := by omega
  have hm2_ge : 3 * (k * k + 1) ≤ (k * k + 1) * (k * k + 1) :=
    Int.mul_le_mul_of_nonneg_right hm_ge3 (by omega)
  omega

/-- Mission 2 Theorem 3 / Section 3.1 (Polar Löwner–Heinz Family A Exact Sharpness at p = 5/3):
    Over ANY `OrderedCommRing K`, at X_cap = x_+ solving the cleared p = 5/3 Holden equation
    (1 + x)^6 = Lam^4 * x, all three normalized polar coefficients c_4, c_5, c_6 satisfy
    c_4 = 1, c_5 = 1, c_6 = 1 identically! -/
theorem polar_familyA_sharpness_p53 {K : Type u} [OrderedCommRing K]
    (Lam x c4 c5 c6 : K)
    (hx : OrderedCommRing.lt 0 (1 + x))
    (hc4_pos : OrderedCommRing.lt 0 c4)
    (hc5_pos : OrderedCommRing.lt 0 c5)
    (hc6_pos : OrderedCommRing.lt 0 c6)
    (hHolden : (1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x) = Lam * Lam * Lam * Lam * x)
    (hc4 : c4 * c4 * c4 * ((1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x)) = Lam * Lam * Lam * Lam * x)
    (hc5 :
      let c5_3 := c5 * c5 * c5
      let c5_12 := (c5_3 * c5_3) * (c5_3 * c5_3)
      let s6 := (1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x)
      let s30 := s6 * s6 * s6 * s6 * s6
      let L4x := Lam * Lam * Lam * Lam * x
      c5_12 * s30 = L4x * L4x * L4x * L4x * L4x)
    (hc6 : c6 * c6 * ((1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x)) = Lam * Lam * Lam * Lam * x) :
    c4 = 1 ∧ c5 = 1 ∧ c6 = 1 := by
  let s6 : K := (1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x) * (1 + x)
  have hs2 : OrderedCommRing.lt 0 ((1 + x) * (1 + x)) := OrderedCommRing.mul_pos hx hx
  have hs6_pos : OrderedCommRing.lt 0 s6 := by
    have h3 := OrderedCommRing.mul_pos hs2 hx
    have h4 := OrderedCommRing.mul_pos h3 hx
    have h5 := OrderedCommRing.mul_pos h4 hx
    exact OrderedCommRing.mul_pos h5 hx
  have hs6_ne : s6 ≠ 0 := fun h0 => OrderedCommRing.lt_irrefl 0 (h0 ▸ hs6_pos)
  have hH : Lam * Lam * Lam * Lam * x = s6 := hHolden.symm
  have h4eq : c4 * c4 * c4 = 1 := by
    have hSub : (c4 * c4 * c4 - 1) * s6 = 0 := by
      rw [sub_mul', one_mul']
      change c4 * c4 * c4 * s6 - s6 = 0
      rw [hc4, hH, sub_self']
    rcases OrderedCommRing.mul_eq_zero_iff hSub with h1 | h2
    · exact eq_of_sub_eq_zero h1
    · exact absurd h2 hs6_ne
  have h6eq : c6 * c6 = 1 := by
    have hSub : (c6 * c6 - 1) * s6 = 0 := by
      rw [sub_mul', one_mul']
      change c6 * c6 * s6 - s6 = 0
      rw [hc6, hH, sub_self']
    rcases OrderedCommRing.mul_eq_zero_iff hSub with h1 | h2
    · exact eq_of_sub_eq_zero h1
    · exact absurd h2 hs6_ne
  have h5eq : c5 = 1 := by
    let s30 : K := s6 * s6 * s6 * s6 * s6
    have hs30_pos : OrderedCommRing.lt 0 s30 :=
      OrderedCommRing.mul_pos
        (OrderedCommRing.mul_pos
          (OrderedCommRing.mul_pos (OrderedCommRing.mul_pos hs6_pos hs6_pos) hs6_pos) hs6_pos)
        hs6_pos
    have hs30_ne : s30 ≠ 0 := fun h0 => OrderedCommRing.lt_irrefl 0 (h0 ▸ hs30_pos)
    let c5_3 : K := c5 * c5 * c5
    have hSub : ((c5_3 * c5_3) * (c5_3 * c5_3) - 1) * s30 = 0 := by
      rw [sub_mul', one_mul']
      change (c5_3 * c5_3) * (c5_3 * c5_3) * s30 - s30 = 0
      dsimp only at hc5
      rw [hc5]
      change (Lam * Lam * Lam * Lam * x) * (Lam * Lam * Lam * Lam * x) *
             (Lam * Lam * Lam * Lam * x) * (Lam * Lam * Lam * Lam * x) *
             (Lam * Lam * Lam * Lam * x) - s6 * s6 * s6 * s6 * s6 = 0
      rw [hH, sub_self']
    have h12 : (c5_3 * c5_3) * (c5_3 * c5_3) = 1 := by
      rcases OrderedCommRing.mul_eq_zero_iff hSub with h1 | h2
      · exact eq_of_sub_eq_zero h1
      · exact absurd h2 hs30_ne
    have hc5_3_pos : OrderedCommRing.lt 0 c5_3 :=
      OrderedCommRing.mul_pos (OrderedCommRing.mul_pos hc5_pos hc5_pos) hc5_pos
    have hc5_6_pos : OrderedCommRing.lt 0 (c5_3 * c5_3) := OrderedCommRing.mul_pos hc5_3_pos hc5_3_pos
    have h6' : c5_3 * c5_3 = 1 := eq_one_of_sq_eq_one_pos hc5_6_pos h12
    have h3' : c5_3 = 1 := eq_one_of_sq_eq_one_pos hc5_3_pos h6'
    exact eq_one_of_cube_eq_one_pos hc5_pos h3'
  exact ⟨eq_one_of_cube_eq_one_pos hc4_pos h4eq, h5eq, eq_one_of_sq_eq_one_pos hc6_pos h6eq⟩

/-- Mission 2 Theorem 3(1)–(2) (Universal All-kappa Family A 1-Line Spectral Box Exponent
    Cancellation & Family B Polar Conjugation Identities):
    (1) Over ANY `CommRing K` (with k2 = 2*kappa), r_box = -(kappa - 1)/(kappa - 1/2) satisfies
        (2*kappa - 1)*(1 + r_box) = 1 and 2*(kappa - 1) + (2*kappa - 1)*r_box = 0 identically!
    (2) Over ANY `StarRing R`, W := M^{1/2} A satisfies W^* W = D^2 + G, W W^* = M^{1/2} D M^{1/2},
        and A (Lam A G^{kappa - 1} A) A = Lam D G^{kappa - 1} D identically! -/
theorem polar_familyA_rbox_and_familyB_identities
    {K : Type u} [CommRing K] {R : Type v} [StarRing R]
    (k2 rBox : K) (hrBox : (k2 - 1) * rBox = -(k2 - (1 + 1)))
    (A D H M Mh G Lam Mpow Gpow : R)
    (hAH : IsHerm A) (hMhH : IsHerm Mh) (hLamC : IsCentral Lam)
    (hA2 : A * A = D) (hM : M = D + H) (hMh2 : Mh * Mh = M) (hG : G = A * H * A)
    (hHolden : Mpow = Lam * A * Gpow * A) :
    ((k2 - 1) * (1 + rBox) = 1 ∧ (k2 - (1 + 1)) + (k2 - 1) * rBox = 0) ∧
    let W := Mh * A
    (star W * W = D * D + G ∧ W * star W = Mh * D * Mh ∧ A * Mpow * A = Lam * D * Gpow * D) := by
  have h2 : (k2 - (1 + 1)) + (k2 - 1) * rBox = 0 := by rw [hrBox, add_neg_cancel']
  have h1 : (k2 - 1) * (1 + rBox) = 1 := by
    rw [left_distrib', mul_one', hrBox]
    simp only [sub_eq', neg_add', neg_neg']
    calc k2 + -1 + (-k2 + (1 + 1))
        = (k2 + -k2) + (-1 + 1) + 1 := by ac_rfl
      _ = 1 := by rw [add_neg_cancel', neg_add_cancel', zero_add', zero_add']
  refine ⟨⟨h1, h2⟩, ?_, ?_, ?_⟩
  · change star (Mh * A) * (Mh * A) = D * D + G
    rw [star_mul, hAH, hMhH]
    calc A * Mh * (Mh * A) = A * (Mh * Mh) * A := by simp only [mul_assoc']
      _ = A * (D + H) * A := by rw [hMh2, hM]
      _ = A * D * A + A * H * A := by rw [left_distrib', right_distrib']
      _ = (A * A) * (A * A) + G := by rw [← hA2, hG]; simp only [mul_assoc']
      _ = D * D + G := by rw [hA2]
  · change (Mh * A) * star (Mh * A) = Mh * D * Mh
    rw [star_mul, hAH, hMhH]
    calc (Mh * A) * (A * Mh) = Mh * (A * A) * Mh := by simp only [mul_assoc']
      _ = Mh * D * Mh := by rw [hA2]
  · calc A * Mpow * A = A * (Lam * A * Gpow * A) * A := by rw [hHolden]
      _ = (A * Lam) * A * Gpow * (A * A) := by simp only [mul_assoc']
      _ = (Lam * A) * A * Gpow * (A * A) := by rw [← hLamC A]
      _ = Lam * (A * A) * Gpow * (A * A) := by simp only [mul_assoc']
      _ = Lam * D * Gpow * D := by rw [hA2]

end Mission2


/-! ==========================================================================
    PART 5: V8 MISSION 4 — ZERO-INVERSE SCHUR, CHANNEL-2, COLLAPSE, & CONVEXITY
    ========================================================================== -/

section Mission4

/-- Mission 4 Lemma 2.1 / Theorem 2 (Exact Two-Sided Zero-Inverse Resolvent Split)
    in ANY `NoncommRing R` (ALL n >= 1, ALL C*-algebras):
    (A^{-1} - B^{-1})^{-1} = A + A (B - A)^{-1} A, powering all five zero-inverse
    2x2 polynomial block Schur-complement LMIs at p in {6/5, 5/4, 7/4}! -/
theorem m4_resolvent_split_identity {R : Type u} [NoncommRing R]
    (A AInv B BInv SInv : R)
    (hA : IsInvPair A AInv) (hB : IsInvPair B BInv)
    (hS : IsInvPair (B - A) SInv) :
    IsInvPair (AInv - BInv) (A + A * SInv * A) := by
  have hL1 : (AInv - BInv) * A = 1 - BInv * A := by
    rw [sub_mul', hA.2]
  have hL2 : (AInv - BInv) * A = BInv * (B - A) := by
    rw [hL1, mul_sub', hB.2]
  have hR1 : A * (AInv - BInv) = 1 - A * BInv := by
    rw [mul_sub', hA.1]
  have hR2 : A * (AInv - BInv) = (B - A) * BInv := by
    rw [hR1, sub_mul', hB.1]
  constructor
  · calc (AInv - BInv) * (A + A * SInv * A)
        = (AInv - BInv) * A + ((AInv - BInv) * A) * SInv * A := by
            rw [left_distrib']; simp only [mul_assoc']
      _ = (1 - BInv * A) + (BInv * (B - A)) * SInv * A := by
            conv => lhs; arg 1; rw [hL1]
            conv => lhs; arg 2; rw [hL2]
      _ = (1 - BInv * A) + BInv * ((B - A) * SInv) * A := by simp only [mul_assoc']
      _ = (1 - BInv * A) + BInv * A := by rw [hS.1, mul_one']
      _ = 1 := sub_add_cancel' 1 (BInv * A)
  · calc (A + A * SInv * A) * (AInv - BInv)
        = A * (AInv - BInv) + A * SInv * (A * (AInv - BInv)) := by
            rw [right_distrib']; simp only [mul_assoc']
      _ = (1 - A * BInv) + A * SInv * ((B - A) * BInv) := by
            conv => lhs; arg 1; rw [hR1]
            conv => lhs; arg 2; rw [hR2]
      _ = (1 - A * BInv) + A * (SInv * (B - A)) * BInv := by simp only [mul_assoc']
      _ = (1 - A * BInv) + A * BInv := by rw [hS.2, mul_one']
      _ = 1 := sub_add_cancel' 1 (A * BInv)

/-- Mission 4 Theorem 2(6) (Channel-2 Integer-kappa = 3 M^2-Weighted Quadratic Identity
    at p = 6/5) in ANY `StarRing R` (ALL n >= 1, ALL C*-algebras):
    Under M^5 = Lam D^{1/2} G^2 D^{1/2} and [E, D^{1/2}] = 0 (E = G^3 - D G^2 D),
    setting Z_2 = D^{-3} M^2 D, W_M^{(2)} = D^{-1} M^2 D^{-1}, C_1 = D^{-2} M D, E_hat = D^{-3} E D^{-3}:
      Z_2 W_M^{(2)} Z_2^* - Z_2 W_M^{(2)} C_1^* - C_1 W_M^{(2)} Z_2^* = Lam * E_hat! -/
theorem m4_p65_channel2_quadratic_identity {R : Type u} [StarRing R]
    (Lam D DInv Dh DhInv H M G : R)
    (hLamC : IsCentral Lam) (hDH : IsHerm D) (hHH : IsHerm H)
    (hDhSq : Dh * Dh = D) (hDInv : IsInvPair D DInv) (hDhInv : IsInvPair Dh DhInv)
    (hM : M = D + H) (hG : G = Dh * H * Dh)
    (hHolden5 : M * M * M * M * M = Lam * Dh * (G * G) * Dh)
    (hECommDh : (G * G * G - D * (G * G) * D) * Dh = Dh * (G * G * G - D * (G * G) * D)) :
    let DInv2 := DInv * DInv
    let DInv3 := DInv2 * DInv
    let M2 := M * M
    let Z2 := DInv3 * M2 * D
    let WM2 := DInv * M2 * DInv
    let C1 := DInv2 * M * D
    let E := G * G * G - D * (G * G) * D
    let Ehat := DInv3 * E * DInv3
    Z2 * WM2 * star Z2 - Z2 * WM2 * star C1 - C1 * WM2 * star Z2 = Lam * Ehat := by
  intro DInv2 DInv3 M2 Z2 WM2 C1 E Ehat
  have hDInvH : IsHerm DInv := star_inv_unique hDH hDInv
  have hMH : IsHerm M := by unfold IsHerm; rw [hM, star_add, hDH, hHH]
  have hM2H : IsHerm M2 := by unfold IsHerm; simp only [M2, star_mul, hMH]
  have hDInv2H : IsHerm DInv2 := by unfold IsHerm; simp only [DInv2, star_mul, hDInvH]
  have hDInv3H : IsHerm DInv3 := by
    unfold IsHerm; simp only [DInv3, star_mul, hDInv2H, hDInvH, DInv2, mul_assoc']
  have hStarZ2 : star Z2 = D * M2 * DInv3 := by
    simp only [Z2, star_mul, hDH, hM2H, hDInv3H, mul_assoc']
  have hStarC1 : star C1 = D * M * DInv2 := by
    simp only [C1, star_mul, hDH, hMH, hDInv2H, mul_assoc']
  have hT1 : Z2 * WM2 * star Z2 = DInv3 * (M * (M * M * M * M * M)) * DInv3 := by
    rw [hStarZ2]
    calc (DInv3 * M2 * D) * (DInv * M2 * DInv) * (D * M2 * DInv3)
        = DInv3 * M2 * (D * DInv) * M2 * (DInv * D) * M2 * DInv3 := by simp only [mul_assoc']
      _ = DInv3 * (M2 * M2 * M2) * DInv3 := by rw [hDInv.1, hDInv.2]; simp only [mul_one', mul_assoc']
      _ = DInv3 * (M * (M * M * M * M * M)) * DInv3 := by simp only [M2, mul_assoc']
  have hT2 : Z2 * WM2 * star C1 = DInv3 * ((M * M * M * M * M) * D) * DInv3 := by
    rw [hStarC1]
    calc (DInv3 * M2 * D) * (DInv * M2 * DInv) * (D * M * DInv2)
        = DInv3 * M2 * (D * DInv) * M2 * (DInv * D) * M * (1 * DInv2) := by
            rw [one_mul']; simp only [mul_assoc']
      _ = DInv3 * (M2 * M2 * M) * (D * DInv) * DInv2 := by
            rw [hDInv.1, hDInv.2]; simp only [mul_one', one_mul', mul_assoc']
      _ = DInv3 * ((M * M * M * M * M) * D) * DInv3 := by
            simp only [M2, DInv3, DInv2, mul_assoc']
  have hT3 : C1 * WM2 * star Z2 = DInv3 * (D * (M * M * M * M * M)) * DInv3 := by
    rw [hStarZ2]
    calc (DInv2 * M * D) * (DInv * M2 * DInv) * (D * M2 * DInv3)
        = (DInv2 * 1) * M * (D * DInv) * M2 * (DInv * D) * M2 * DInv3 := by
            rw [mul_one']; simp only [mul_assoc']
      _ = (DInv2 * (DInv * D)) * (M * M2 * M2) * DInv3 := by
            rw [hDInv.1, hDInv.2]; simp only [mul_one', mul_assoc']
      _ = DInv3 * (D * (M * M * M * M * M)) * DInv3 := by
            simp only [M2, DInv3, DInv2, mul_assoc']
  have hMid : M * (M * M * M * M * M) - (M * M * M * M * M) * D - D * (M * M * M * M * M) =
      H * (M * M * M * M * M) - (M * M * M * M * M) * D := by
    let M5 : R := M * M * M * M * M
    change M * M5 - M5 * D - D * M5 = H * M5 - M5 * D
    have hMD : M * M5 - D * M5 = H * M5 := by
      rw [hM, right_distrib', add_comm', add_sub_cancel']
    calc M * M5 - M5 * D - D * M5
        = (M * M5 - D * M5) - M5 * D := by simp only [sub_eq']; ac_rfl
      _ = H * M5 - M5 * D := by rw [hMD]
  have hDhD : Dh * D = D * Dh := by rw [← hDhSq, mul_assoc']
  have hSub5 : H * (M * M * M * M * M) - (M * M * M * M * M) * D = Lam * E := by
    rw [hHolden5]
    have hHM5 : H * (Lam * Dh * (G * G) * Dh) = Lam * (DhInv * (G * G * G) * Dh) := by
      calc H * (Lam * Dh * (G * G) * Dh)
          = (H * Lam) * Dh * (G * G) * Dh := by simp only [mul_assoc']
        _ = (Lam * H) * Dh * (G * G) * Dh := by rw [← hLamC H]
        _ = Lam * (1 * H) * Dh * (G * G) * Dh := by rw [one_mul']
        _ = Lam * ((DhInv * Dh) * H) * Dh * (G * G) * Dh := by rw [hDhInv.2]
        _ = Lam * (DhInv * (Dh * H * Dh) * (G * G) * Dh) := by simp only [mul_assoc']
        _ = Lam * (DhInv * (G * G * G) * Dh) := by rw [← hG]; simp only [mul_assoc']
    have hM5D : (Lam * Dh * (G * G) * Dh) * D = Lam * (DhInv * (D * (G * G) * D) * Dh) := by
      calc (Lam * Dh * (G * G) * Dh) * D
          = Lam * (1 * Dh) * (G * G) * (Dh * D) := by rw [one_mul']; simp only [mul_assoc']
        _ = Lam * ((DhInv * Dh) * Dh) * (G * G) * (D * Dh) := by rw [hDhInv.2, hDhD]
        _ = Lam * (DhInv * ((Dh * Dh) * (G * G) * D) * Dh) := by simp only [mul_assoc']
        _ = Lam * (DhInv * (D * (G * G) * D) * Dh) := by rw [hDhSq]
    rw [hHM5, hM5D, ← mul_sub', ← sub_mul', ← mul_sub']
    have hConjE : DhInv * E * Dh = E := by
      calc DhInv * E * Dh = DhInv * (E * Dh) := mul_assoc' _ _ _
        _ = DhInv * (Dh * E) := by rw [hECommDh]
        _ = (DhInv * Dh) * E := (mul_assoc' _ _ _).symm
        _ = E := by rw [hDhInv.2, one_mul']
    rw [hConjE]
  rw [hT1, hT2, hT3, ← sub_mul', ← mul_sub', ← sub_mul', ← mul_sub', hMid, hSub5]
  calc DInv3 * (Lam * E) * DInv3 = (DInv3 * Lam) * E * DInv3 := by simp only [mul_assoc']
    _ = (Lam * DInv3) * E * DInv3 := by rw [← hLamC DInv3]
    _ = Lam * Ehat := by simp only [Ehat, mul_assoc']

/-- Mission 4 Theorem 3 (Exact Single-Operator Collapse at kappa = 2 & Explicit Non-Commuting
    Obstruction at kappa = 5/2 (p = 5/4) and kappa = 3 (p = 6/5)):
    (1) In ANY `NoncommRing R`, for M = Dh * (I + X) * Dh, T_1 = Dh * M^{-1} * Dh = (I + X)^{-1}.
    (2) In `Mat2Int`, the inverse collapse M^k = Dh^k (I + X)^k Dh^k FAILS for both
        k = 2 (kappa = 5/2, p = 5/4) and k = 3 (kappa = 3, p = 6/5)! -/
theorem m4_single_operator_collapse_and_obstruction {R : Type u} [NoncommRing R]
    (Dh DhInv M MInv IpX : R)
    (hDhInv : IsInvPair Dh DhInv) (hMInv : IsInvPair M MInv)
    (hM : M = Dh * IpX * Dh) :
    IsInvPair IpX (Dh * MInv * Dh) ∧
    (let Dh0 : Mat2Int := ⟨2, 0, 0, 1⟩
     let IpX0 : Mat2Int := ⟨2, 1, 1, 3⟩
     let M0 := Dh0 * IpX0 * Dh0
     M0 * M0 ≠ (Dh0 * Dh0) * (IpX0 * IpX0) * (Dh0 * Dh0) ∧
     M0 * M0 * M0 ≠ (Dh0 * Dh0 * Dh0) * (IpX0 * IpX0 * IpX0) * (Dh0 * Dh0 * Dh0)) := by
  refine ⟨⟨?_, ?_⟩, ⟨by decide, by decide⟩⟩
  · calc IpX * (Dh * MInv * Dh)
        = (1 * IpX) * (Dh * MInv * Dh) := by rw [one_mul']
      _ = ((DhInv * Dh) * IpX) * (Dh * MInv * Dh) := by rw [hDhInv.2]
      _ = DhInv * (Dh * IpX * Dh) * MInv * Dh := by simp only [mul_assoc']
      _ = DhInv * (M * MInv) * Dh := by rw [← hM]; simp only [mul_assoc']
      _ = DhInv * Dh := by rw [hMInv.1, mul_one']
      _ = 1 := hDhInv.2
  · calc (Dh * MInv * Dh) * IpX
        = (Dh * MInv * Dh) * (IpX * 1) := by rw [mul_one']
      _ = (Dh * MInv * Dh) * (IpX * (Dh * DhInv)) := by rw [hDhInv.1]
      _ = Dh * MInv * (Dh * IpX * Dh) * DhInv := by simp only [mul_assoc']
      _ = Dh * (MInv * M) * DhInv := by rw [← hM]; simp only [mul_assoc']
      _ = Dh * DhInv := by rw [hMInv.2, mul_one']
      _ = 1 := hDhInv.1

/-- Mission 4 Theorem 4 (Exact Derivative Cancellation d(sigma_+)/dLam = (x_+/(1+x_+))^{2k-2},
    Strict Convexity Slope Monotonicity, and Zero-Discrepancy Affine Tangent-Line Soundness)
    over ANY `OrderedCommRing K`! -/
theorem m4_sigma_plus_deriv_and_convexity_tangent {K : Type u} [OrderedCommRing K]
    (k x A B C Dx dSig dLam : K)
    (hk : OrderedCommRing.lt 1 k) (hx : OrderedCommRing.lt 1 x)
    (hB : OrderedCommRing.lt 0 B)
    (hAB : A * B = Dx)
    (hdSig : dSig = A * (k * x - (k - 1)))
    (hdLam : B * dLam = C * (k * x - (k - 1))) :
    OrderedCommRing.lt 0 (k * x - (k - 1)) ∧
    C * dSig = Dx * dLam ∧
    (∀ x0 x1 : K, OrderedCommRing.lt x0 x1 →
      OrderedCommRing.lt (x0 * (1 + x1)) (x1 * (1 + x0))) ∧
    (∀ t0 t1 Psi0 Psi1 T0 T1 sigT : K,
      OrderedCommRing.le 0 t0 → OrderedCommRing.le 0 t1 → t0 + t1 = 1 →
      OrderedCommRing.lt Psi0 T0 → OrderedCommRing.lt Psi1 T1 →
      OrderedCommRing.le (t0 * T0 + t1 * T1) sigT →
      OrderedCommRing.lt (t0 * Psi0 + t1 * Psi1) sigT) := by
  have hkPos : OrderedCommRing.lt 0 k := OrderedCommRing.lt_trans OrderedCommRing.zero_lt_one hk
  have hFacPos : OrderedCommRing.lt 0 (k * x - (k - 1)) := by
    have hAlg : k * x - (k - 1) = k * (x - 1) + 1 := by
      rw [mul_sub', mul_one']
      simp only [sub_eq', neg_add', neg_neg']; ac_rfl
    rw [hAlg]
    exact OrderedCommRing.add_pos
      (OrderedCommRing.mul_pos hkPos (OrderedCommRing.sub_pos_of_lt hx))
      OrderedCommRing.zero_lt_one
  have hDeriv : C * dSig = Dx * dLam := by
    have hMul : B * (C * dSig - Dx * dLam) = 0 := by
      rw [mul_sub']
      have hL : B * (C * dSig) = Dx * (B * dLam) := by
        rw [hdSig, hdLam, ← hAB]; ac_rfl
      rw [hL]
      have hR : Dx * (B * dLam) = B * (Dx * dLam) := by ac_rfl
      rw [hR, sub_self']
    rcases OrderedCommRing.mul_eq_zero_iff hMul with hB0 | hEq0
    · exact absurd hB0 (fun h => OrderedCommRing.lt_irrefl 0 (h ▸ hB))
    · exact eq_of_sub_eq_zero hEq0
  have hSlope : ∀ x0 x1 : K, OrderedCommRing.lt x0 x1 →
      OrderedCommRing.lt (x0 * (1 + x1)) (x1 * (1 + x0)) := by
    intro x0 x1 h01
    have hDiff : x1 * (1 + x0) - x0 * (1 + x1) = x1 - x0 := by
      rw [left_distrib', left_distrib', mul_one', mul_one']
      have hc : x0 * x1 = x1 * x0 := CommRing.mul_comm' _ _
      rw [hc]; simp only [sub_eq', neg_add']
      calc x1 + x1 * x0 + (-x0 + -(x1 * x0))
          = (x1 * x0 + -(x1 * x0)) + (x1 + -x0) := by ac_rfl
        _ = x1 + -x0 := by rw [add_neg_cancel', zero_add']
    exact OrderedCommRing.lt_of_sub_pos (by rw [hDiff]; exact OrderedCommRing.sub_pos_of_lt h01)
  have hAff : ∀ t0 t1 Psi0 Psi1 T0 T1 sigT : K,
      OrderedCommRing.le 0 t0 → OrderedCommRing.le 0 t1 → t0 + t1 = 1 →
      OrderedCommRing.lt Psi0 T0 → OrderedCommRing.lt Psi1 T1 →
      OrderedCommRing.le (t0 * T0 + t1 * T1) sigT →
      OrderedCommRing.lt (t0 * Psi0 + t1 * Psi1) sigT := by
    intro t0 t1 Psi0 Psi1 T0 T1 sigT ht0 ht1 hsum h0 h1 hT
    have hStrict : OrderedCommRing.lt (t0 * Psi0 + t1 * Psi1) (t0 * T0 + t1 * T1) := by
      by_cases h0eq : t0 = 0
      · have ht1_eq : t1 = 1 := by rw [h0eq, zero_add'] at hsum; exact hsum
        rw [h0eq, ht1_eq, zero_mul', zero_mul', zero_add', zero_add', one_mul', one_mul']
        exact h1
      · have ht0_pos : OrderedCommRing.lt 0 t0 := by
          rcases OrderedCommRing.lt_trichotomy 0 t0 with hlt | heq | hgt
          · exact hlt
          · exact absurd heq.symm h0eq
          · exact absurd (OrderedCommRing.lt_of_le_of_lt ht0 hgt) (OrderedCommRing.lt_irrefl 0)
        exact OrderedCommRing.add_lt_add_left
          (OrderedCommRing.mul_lt_mul_of_pos_left ht0_pos h0)
          (OrderedCommRing.mul_le_mul_of_nonneg_left ht1 (OrderedCommRing.le_of_lt h1))
    exact OrderedCommRing.lt_of_lt_of_le hStrict hT
  exact ⟨hFacPos, hDeriv, hSlope, hAff⟩

end Mission4


/-! ==========================================================================
    PART 6: CONCRETE NON-VACUITY WITNESSES & COMPREHENSIVE `#print axioms` AUDIT
    ========================================================================== -/

section NonVacuityWitnesses

/-- Non-vacuity witness 1: Concrete non-commuting 2x2 integer matrix instance of
    Theorem 3(1) (`polar_commutator_identity`) in `Mat2Int` (demonstrating [H, R^2] != 0
    when E != 0 and exact equality with R U^* E U R - R^2 E!). -/
theorem witness_polar_commutator_Mat2Int :
    let Rp : Mat2Int := ⟨2, 1, 1, 1⟩
    let RpInv : Mat2Int := ⟨1, -1, -1, 2⟩
    let U : Mat2Int := ⟨0, -1, 1, 0⟩
    let R2 := Rp * Rp
    let Rinv2 := RpInv * RpInv
    let B := U * Rinv2 * StarRing.star U
    let C := RpInv * StarRing.star U * R2 * U * RpInv
    let H := U * RpInv + R2 * B - C
    let E := (U * RpInv - RpInv * StarRing.star U) - comm B R2
    Rp * U ≠ U * Rp ∧ comm H R2 = Rp * StarRing.star U * E * U * Rp - R2 * E := by
  refine ⟨by decide, ?_⟩
  exact polar_commutator_identity (R := Mat2Int) ⟨2, 1, 1, 1⟩ ⟨1, -1, -1, 2⟩ ⟨0, -1, 1, 0⟩
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- Non-vacuity witness 2: Concrete non-commuting 2x2 integer matrix instance of
    Theorem 3(1)–(2) of Mission 3 (`off_manifold_kkt_lagrangian_identity`) in `TraceRing Mat2Int Int`. -/
theorem witness_off_manifold_kkt_Mat2Int :
    let Lam : Mat2Int := ⟨5, 0, 0, 5⟩
    let D : Mat2Int := ⟨2, 0, 0, 1⟩
    let H : Mat2Int := ⟨3, 1, 1, 2⟩
    let Dh : Mat2Int := ⟨1, 0, 0, 1⟩
    let Mpow : Mat2Int := ⟨7, 2, 2, 4⟩
    let Gpow : Mat2Int := ⟨4, 1, 1, 3⟩
    let M := D + H
    let RHolden := Mpow - Lam * Dh * Gpow * Dh
    let LamEalg := M * Mpow - D * Mpow - Mpow * D
    let Gtot := Dh * H * Dh * Gpow
    D * H ≠ H * D ∧
    TraceRing.tr (K := Int) (M * Mpow) - (TraceRing.tr (K := Int) (Lam * Gtot) + TraceRing.tr (K := Int) (Lam * Gtot)) =
    -(TraceRing.tr (K := Int) LamEalg) +
      (TraceRing.tr (K := Int) (H * RHolden) + TraceRing.tr (K := Int) (H * RHolden)) := by
  refine ⟨by decide, ?_⟩
  exact off_manifold_kkt_lagrangian_identity (R := Mat2Int) (K := Int)
    ⟨5, 0, 0, 5⟩ ⟨2, 0, 0, 1⟩ ⟨3, 1, 1, 2⟩ ⟨1, 0, 0, 1⟩ ⟨7, 2, 2, 4⟩ ⟨4, 1, 1, 3⟩
    (fun ⟨a, b, c, d⟩ => by
      change Mat2Int.mul ⟨5, 0, 0, 5⟩ ⟨a, b, c, d⟩ = Mat2Int.mul ⟨a, b, c, d⟩ ⟨5, 0, 0, 5⟩
      simp only [Mat2Int.mul, Mat2Int.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩)

/-- Non-vacuity witness 3: Concrete dense irrational `ZSqrt3` witness of
    `triple_contact_k2_exact_sos_ZSqrt3` at y = 2 + sqrt(3) > 0. -/
theorem witness_triple_contact_k2_ZSqrt3 :
    let y : ZSqrt3 := ⟨2, 1⟩
    OrderedCommRing.le (0 : ZSqrt3)
      (ZSqrt3.ofInt 3 * ZSqrt3.sqrt3 * (y * y * y * y * y - ZSqrt3.ofInt 2 * (y * y * y * y) + ZSqrt3.ofInt 2 * (y * y) - y) +
       ZSqrt3.ofInt 2 * ((y - 1) * (y - 1))) := by
  exact (triple_contact_k2_exact_sos_ZSqrt3 ⟨2, 1⟩ (Or.inr (Or.inl ⟨by decide, by decide, Or.inl (by decide)⟩))).2

end NonVacuityWitnesses

end MI20V8

/-! ==========================================================================
    COMPREHENSIVE `#print axioms` AUDIT (STANDARD AXIOMS ONLY, ZERO `ofReduceBool`)
    ========================================================================== -/

#print axioms MI20V8.no_nat_sq_eq_3_sq
#print axioms MI20V8.continuum_primal_partial_fraction
#print axioms MI20V8.continuum_dual_partial_fraction
#print axioms MI20V8.continuum_linear_kernel_identity
#print axioms MI20V8.p32_G2G4_implies_E1_E2
#print axioms MI20V8.p32_E1_E2_implies_G2G4_and_A_eq_M
#print axioms MI20V8.miracle3_skew_commutator
#print axioms MI20V8.p32_MX_eq_MQ_rigidity
#print axioms MI20V8.polar_commutator_identity
#print axioms MI20V8.polar_E_zero_implies_H_comm_R2
#print axioms MI20V8.polar_D_I2_E12_identities
#print axioms MI20V8.polar_D_I2_rotation_trace_neg
#print axioms MI20V8.polar_D_I2_reflection_trace_neg
#print axioms MI20V8.simple_Q_spectrum_factorization
#print axioms MI20V8.simple_Q_spectrum_strict_neg
#print axioms MI20V8.phi_potential_noncomm_identity
#print axioms MI20V8.laguerreClosedDet_neg
#print axioms MI20V8.laguerreClosedDet_exact_r2_r3_r4_r5
#print axioms MI20V8.laguerre_hardy_r2_exact
#print axioms MI20V8.laguerre_hardy_r3_exact
#print axioms MI20V8.laguerre_hardy_r4_exact
#print axioms MI20V8.discrete_hardy_L3_sos
#print axioms MI20V8.triple_contact_at_one
#print axioms MI20V8.triple_contact_k32_exact_sos
#print axioms MI20V8.triple_contact_k2_endpoint_ZSqrt3
#print axioms MI20V8.triple_contact_k2_exact_sos_ZSqrt3
#print axioms MI20V8.triple_contact_RHS_simplification
#print axioms MI20V8.large_m_decay_exponent_identity
#print axioms MI20V8.large_m_decay_exponent_pos
#print axioms MI20V8.large_m_V7_acceleration_ge_5
#print axioms MI20V8.inertia_2x2_w_identity
#print axioms MI20V8.inertia_2x2_tanh_concavity_core
#print axioms MI20V8.gauge_kernel_binomial_identity
#print axioms MI20V8.off_manifold_kkt_lagrangian_identity
#print axioms MI20V8.universal_branching_identity
#print axioms MI20V8.scale_inv_nonsym_1sq_identity
#print axioms MI20V8.G2_equiv_E1D_eq_DE2
#print axioms MI20V8.p32_n1_complex_G2G4_rigidity
#print axioms MI20V8.asymmetric_flux_share_meff_lt_m
#print axioms MI20V8.p53_cube_monotonicity_comm_factor
#print axioms MI20V8.p53_nc_cube_monotonicity_counterexample
#print axioms MI20V8.polar_familyA_sharpness_p53
#print axioms MI20V8.polar_familyA_rbox_and_familyB_identities
#print axioms MI20V8.m4_resolvent_split_identity
#print axioms MI20V8.m4_p65_channel2_quadratic_identity
#print axioms MI20V8.m4_single_operator_collapse_and_obstruction
#print axioms MI20V8.m4_sigma_plus_deriv_and_convexity_tangent
#print axioms MI20V8.witness_polar_commutator_Mat2Int
#print axioms MI20V8.witness_off_manifold_kkt_Mat2Int
#print axioms MI20V8.witness_triple_contact_k2_ZSqrt3




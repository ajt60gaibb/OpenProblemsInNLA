import Lee.Direction
import Mathlib.Analysis.Matrix.Order

/-!
The geometric part of the proof. Separate the four local matrix
statements from the aggregation and error estimates. The local statements
are propositions, never axioms. Unrestricted.lean supplies all four proofs.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Block Lee.Cost Matrix NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

structure Triple where
  a : ℝ
  b : ℝ
  c : ℝ

def Triple.score (v : Triple) (t r : ℝ) := v.a - t*v.b - r*v.c

def Triple.Close (x y : Triple) (d : ℝ) : Prop :=
  |x.a-y.a| ≤ d ∧ |x.b-y.b| ≤ d ∧ |x.c-y.c| ≤ d

def Triple.scale (x : Triple) (w : ℝ) : Triple := ⟨w*x.a,w*x.b,w*x.c⟩

def totals {l : ℕ} (f : Fin l → Triple) : Triple :=
  ⟨∑ i, (f i).a, ∑ i, (f i).b, ∑ i, (f i).c⟩

structure Input where
  n : ℕ
  Q : Matrix (Fin n) (Fin n) ℂ
  Z : Matrix (Fin n) (Fin n) ℂ
  hQ : Q.IsHermitian
  hZ : Z.PosSemidef

def Input.triple (x : Input) (m : ℕ) (p : ℝ) : Triple :=
  ⟨schattenNorm p x.Z ^ p, negTrace p (linearize x.Q x.Z),
    ((m:ℝ)-1) ^ (1-p) * posTrace p x.Q - negTrace p x.Q⟩

def Input.budget (x : Input) (p : ℝ) := schattenNorm p (matrixAbs x.Q + x.Z) ^ p
def Input.radius (x : Input) (d : ℝ) : Prop := 0 < d ∧ ‖x.Q‖ ≤ d ∧ ‖x.Z‖ ≤ d

/-- Two directions of the block transfer. -/
def ToBlock (p : ℝ) : Prop :=
  ∀ n : ℕ, ∀ X Y : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef → Y.PosSemidef →
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef ∧
      schattenNorm p Z ^ p = fidelityPower p X Y ∧
      negTrace p (linearize (X-Y) Z) ≤ spectralSum (fun x => x ^ p) Y

def FromBlock (p : ℝ) : Prop :=
  ∀ x : Input, ∃ X Y : Matrix (Fin x.n) (Fin x.n) ℂ, X.PosSemidef ∧ Y.PosSemidef ∧
    X-Y = x.Q ∧ fidelityPower p X Y = schattenNorm p x.Z ^ p ∧
    spectralSum (fun z => z ^ p) Y ≤ negTrace p (linearize x.Q x.Z)

/-- Decomposition into a finite family of overlapping spectral bands. -/
def Bands (m : ℕ) (p : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∀ x : Input,
    ∃ (l : ℕ) (y : Fin l → Input) (d : Fin l → ℝ),
      (∀ i, (y i).radius (d i)) ∧
      (∑ i, ((y i).n:ℝ) * (d i)^p) ≤ 2^(4*bandwidth m e) * x.budget p ∧
      (x.triple m p).Close (totals (fun i => (y i).triple m p)) (nu m e / 2 * x.budget p)

/-- Approximate just three traces on bounded inputs, allowing a positive
scalar multiple of the output. This is the use of the pencil argument. -/
def ThreeTraces (m : ℕ) (p : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∀ (x : Input) (d : ℝ), x.radius d →
    ∃ (y : Input) (w : ℝ), y.n ≤ small m e ∧ 0 ≤ w ∧
      (x.triple m p).Close ((y.triple m p).scale w) (tau m e * ((x.n:ℝ) * d^p))

variable {m : ℕ} {p t r e : ℝ}

theorem toBlock_of_representation (hp : 0 < p)
    (rep : ∀ n, DeterminantalRepresentation (Fin n)) : ToBlock p := by
  intro n X Y hx hy
  obtain ⟨Z,hz,_,h⟩ := forward_of_representation (rep n) hx hy
  exact ⟨Z,hz,(h p hp).1,(h p hp).2.le⟩

theorem score_error {x y : Triple} {d K : ℝ} (ht : 0 ≤ t) (hk : t ≤ K)
    (hr : 0 ≤ r) (hrt : r ≤ t) (h : x.Close y d) :
    x.score t r ≤ y.score t r + (1+2*K)*d := by
  obtain ⟨ha,hb,hc⟩ := h
  have hd := (abs_nonneg _).trans ha
  have h₁ := (le_abs_self _).trans ha
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hr
  unfold Triple.score
  linarith [mul_le_mul_of_nonneg_right hk hd, mul_le_mul_of_nonneg_right (hrt.trans hk) hd]

theorem local_score (_hm : 2 ≤ m) (_hp : 1 < p) (back : FromBlock p)
    (ht : 0 ≤ t) (test : Tests m (small m e) p t r)
    (x : Input) (hs : x.n ≤ small m e) : (x.triple m p).score t r ≤ 0 := by
  obtain ⟨X,Y,hx,hy,hxy,hu,hv⟩ := back x
  have hb := test _ hs X Y hx hy
  rw [hu, traceGap, hxy] at hb
  simp only [Input.triple, Triple.score]
  linarith [mul_le_mul_of_nonneg_left hv ht]

theorem score_bound (hm : 2 ≤ m) (hp : 1 < p) (he : 0 < e) (he' : e < 1)
    (back : FromBlock p) (bands : Bands m p) (comp : ThreeTraces m p)
    (ht : 0 ≤ t) (hk : t ≤ Paper.K m) (hr : 0 ≤ r) (hrt : r ≤ t)
    (test : Tests m (small m e) p t r) (x : Input) :
    (x.triple m p).score t r ≤ e / Paper.K m * x.budget p := by
  let K := Paper.K m
  have hK : 0 < K := Paper.K_pos hm
  obtain ⟨l,y,d,hd,hs,hclose⟩ := bands e he he' x
  have hτ : 0 ≤ tau m e := by
    have := nu_pos hm he
    unfold tau
    positivity
  have hb (i : Fin l) : ((y i).triple m p).score t r ≤
      (1+2*K) * tau m e * (((y i).n:ℝ)*d i ^ p) := by
    obtain ⟨z,w,hz,hw,ha⟩ := comp e he he' (y i) (d i) (hd i)
    have hl := local_score hm hp back ht test z hz
    have h := score_error ht hk hr hrt ha
    rw [show ((z.triple m p).scale w).score t r = w * (z.triple m p).score t r by
      simp only [Triple.score, Triple.scale]; ring] at h
    exact h.trans ((add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hw hl)).trans_eq
      (mul_assoc _ _ _).symm)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)
  rw [← Finset.mul_sum] at hh
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have h₂ := score_error ht hk hr hrt hclose
  have hsum : (totals fun i => (y i).triple m p).score t r =
      ∑ i, ((y i).triple m p).score t r := by
    simp only [totals, Triple.score, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum] at h₂
  refine h₂.trans ((add_le_add_left h₁ _).trans ?_)
  change (1+2*K) * tau m e * (2^(4*bandwidth m e) * x.budget p) +
    (1+2*K) * (nu m e / 2 * x.budget p) ≤ e / K * x.budget p
  have heq : nu m e = e/(K*(1+2*K)) := rfl
  unfold tau
  rw [heq]
  apply le_of_eq
  field_simp
  ring

end Lee.Cert

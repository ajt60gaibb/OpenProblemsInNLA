import Mathlib

/-!
# MF-25, Conjecture 2: `d(m) / m² → 1`

Problem MF-25 of *Open Problems in Numerical Linear Algebra* asks for the largest degree `d(m)`
such that the real polynomials of degree exactly `d(m)` computable with at most `m` nonscalar
multiplications are dense (Euclidean topology on coefficient vectors) among all real polynomials
of degree exactly `d(m)`.

* `MF25.d_isGreatest` : `d m` is a genuine maximum, for every `m`.
* `MF25.d_upper` : `d m + 1 ≤ m² + 4m + 2` (parameter count, algebraic dependence).
* `MF25.computable_main`, `MF25.d_lower` : an explicit program evaluates *every* real polynomial of
  degree `q²((r²+r+1)q² + Ds r)` exactly with `cost r q = (r+2)q² + O_r(q)` products.
* `MF25.computable_all_degrees` : for `b < 1` and `m` large, every real polynomial of degree at
  most `b m²` is evaluated exactly with `m` products; `MF25.covers_all_degrees` is the MF-25 form.
* `MF25.tendsto_d_div_sq` : `d m / m² → 1` (**Conjecture 2**).
* `MF25.sqrt_upper`, `MF25.sqrt_lower` : `(1+o(1))√n` products suffice for every real polynomial of
  degree at most `n`, and `√n - 2` are necessary.
-/

open Polynomial Filter Topology

namespace MF25

/-! ### The computational model and the statement -/

/-- `Chain m V`: there is a straight-line program with `m` nonscalar multiplications, started from
`1, X`, such that `V` is the real span of everything available after the `m` multiplications.
Each multiplication takes two available polynomials; real linear combinations are free. -/
inductive Chain : ℕ → Submodule ℝ ℝ[X] → Prop
  | base : Chain 0 (Submodule.span ℝ {1, X})
  | mul {m : ℕ} {V : Submodule ℝ ℝ[X]} {L R : ℝ[X]} :
      Chain m V → L ∈ V → R ∈ V → Chain (m + 1) (V ⊔ Submodule.span ℝ {L * R})

/-- The set `Π*_{2^m}` of polynomials computable with at most `m` nonscalar multiplications. -/
def Computable (m : ℕ) : Set ℝ[X] := {p | ∃ k ≤ m, ∃ V, Chain k V ∧ p ∈ V}

/-- The set `Π_r` of real polynomials of degree exactly `r`. -/
def PolyDeg (r : ℕ) : Set ℝ[X] := {p | p.degree = (r : WithBot ℕ)}

/-- The monomial coefficient vector in `ℝ^{r+1}` with its Euclidean topology. -/
noncomputable def coeffVec (r : ℕ) (p : ℝ[X]) : EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.toLp 2 (fun i => p.coeff i)

/-- `Π_r ⊆ closure (Π*_{2^m} ∩ Π_r)` in coefficient space. -/
def Covers (m r : ℕ) : Prop :=
  coeffVec r '' PolyDeg r ⊆ closure (coeffVec r '' (Computable m ∩ PolyDeg r))

/-- `d(m)`; by `d_isGreatest` below the supremum is a maximum. -/
noncomputable def d (m : ℕ) : ℕ := sSup {r | Covers m r}

/-! ### Upper bound by parameter counting -/

section Upper
open MvPolynomial in
/-- parameter names: gate number `k`, kind (left/right factor, or output), and the index used -/
abbrev PIdx (m : ℕ) := (Σ k : Fin m, (Fin 2 × Fin (k.1 + 2))) ⊕ Fin (m + 2)

lemma card_PIdx (m : ℕ) : Fintype.card (PIdx m) = m ^ 2 + 4 * m + 2 := by
  have h : ∀ n : ℕ, ∑ k : Fin n, 2 * (k.1 + 2) = n ^ 2 + 3 * n := by
    intro n
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 * (k + 2)) n]
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  simp only [PIdx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, h]
  ring

/-- The generic list of available polynomials for coefficient arrays `α, β`, over any ring. -/
noncomputable def gen {A : Type} [CommRing A] (α β : ℕ → ℕ → A) : ℕ → (ℕ → A[X])
  | 0 => fun j => if j = 0 then 1 else X
  | k + 1 => fun j => if j < k + 2 then gen α β k j else
      (∑ i ∈ Finset.range (k + 2), Polynomial.C (α k i) * gen α β k i) *
      (∑ i ∈ Finset.range (k + 2), Polynomial.C (β k i) * gen α β k i)

lemma gen_map {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (α β : ℕ → ℕ → A) (k j : ℕ) :
    (gen α β k j).map φ = gen (fun s i => φ (α s i)) (fun s i => φ (β s i)) k j := by
  induction k generalizing j with
  | zero => simp only [gen]; split_ifs <;> simp
  | succ k ih =>
    simp only [gen]
    split_ifs with h
    · exact ih j
    · simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_C, ih]

lemma gen_congr {A : Type} [CommRing A] (α β α' β' : ℕ → ℕ → A) (k : ℕ)
    (h : ∀ s < k, ∀ i < s + 2, α s i = α' s i ∧ β s i = β' s i) (j : ℕ) :
    gen α β k j = gen α' β' k j := by
  induction k generalizing j with
  | zero => simp [gen]
  | succ k ih =>
    have ih' := ih (fun s hs i hi => h s (by omega) i hi)
    simp only [gen]
    split_ifs with h0
    · exact ih' j
    · congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [ih' i, (h k (by omega) i (Finset.mem_range.1 hi)).1]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [ih' i, (h k (by omega) i (Finset.mem_range.1 hi)).2]

lemma chain_gen {k : ℕ} {V : Submodule ℝ ℝ[X]} (h : Chain k V) :
    ∃ α β : ℕ → ℕ → ℝ, ∀ p ∈ V, ∃ c : ℕ → ℝ,
      p = ∑ i ∈ Finset.range (k + 2), Polynomial.C (c i) * gen α β k i := by
  induction h with
  | base =>
    refine ⟨0, 0, fun p hp => ?_⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hp
    refine ⟨fun i => if i = 0 then a else b, ?_⟩
    simp [Finset.sum_range_succ, gen, Polynomial.smul_eq_C_mul]
  | @mul k V L R _ hL hR ih =>
    obtain ⟨α, β, H⟩ := ih
    obtain ⟨cL, hcL⟩ := H L hL
    obtain ⟨cR, hcR⟩ := H R hR
    refine ⟨fun s i => if s = k then cL i else α s i, fun s i => if s = k then cR i else β s i, ?_⟩
    have hg : ∀ j, gen (fun s i => if s = k then cL i else α s i)
        (fun s i => if s = k then cR i else β s i) k j = gen α β k j := by
      intro j
      refine gen_congr _ _ _ _ k (fun s hs i _ => ?_) j
      simp [Nat.ne_of_lt hs]
    intro p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 ht
    obtain ⟨c, hc⟩ := H q hq
    refine ⟨fun i => if i < k + 2 then c i else b, ?_⟩
    rw [Finset.sum_range_succ]
    have e1 : ∑ i ∈ Finset.range (k + 2), Polynomial.C (if i < k + 2 then c i else b) *
        gen (fun s i => if s = k then cL i else α s i)
        (fun s i => if s = k then cR i else β s i) (k + 1) i = q := by
      rw [hc]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only [gen, hi', ite_true, hg]
    rw [show k + 1 + 1 = k + 2 from rfl, e1]
    simp only [gen, lt_irrefl, ite_false, ite_true, hg]
    rw [← hcL, ← hcR, Polynomial.smul_eq_C_mul]

lemma chain_mono {k : ℕ} {V : Submodule ℝ ℝ[X]} (h : Chain k V) : (1 : ℝ[X]) ∈ V := by
  induction h with
  | base => exact Submodule.subset_span (by simp)
  | mul _ _ _ ih => exact Submodule.mem_sup_left ih

lemma chain_pad {k : ℕ} {V : Submodule ℝ ℝ[X]} (h : Chain k V) (n : ℕ) :
    ∃ W, Chain (k + n) W ∧ V ≤ W := by
  induction n with
  | zero => exact ⟨V, h, le_rfl⟩
  | succ n ih =>
    obtain ⟨W, hW, hVW⟩ := ih
    exact ⟨_, Chain.mul hW (chain_mono hW) (chain_mono hW), hVW.trans le_sup_left⟩

/-- the parameter of the output coefficient `i` -/
noncomputable def pOut (m i : ℕ) : MvPolynomial (PIdx m) ℝ :=
  if h : i < m + 2 then MvPolynomial.X (Sum.inr ⟨i, h⟩) else 0

/-- the parameter of the factor `t` of gate `s` at index `i` -/
noncomputable def pGate (m : ℕ) (t : Fin 2) (s i : ℕ) : MvPolynomial (PIdx m) ℝ :=
  if h : s < m ∧ i < s + 2 then
    MvPolynomial.X (Sum.inl (⟨⟨s, h.1⟩, (t, ⟨i, h.2⟩)⟩ : Σ k : Fin m, (Fin 2 × Fin (k.1 + 2))))
  else 0

/-- the generic output over the parameter ring -/
noncomputable def genOut (m : ℕ) : (MvPolynomial (PIdx m) ℝ)[X] :=
  ∑ i ∈ Finset.range (m + 2),
    Polynomial.C (pOut m i) * gen (pGate m 0) (pGate m 1) m i

lemma computable_eval {m : ℕ} {p : ℝ[X]} (hp : p ∈ Computable m) :
    ∃ θ : PIdx m → ℝ, ∀ e, p.coeff e = MvPolynomial.eval θ ((genOut m).coeff e) := by
  obtain ⟨k, hk, V, hV, hpV⟩ := hp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨W, hW, hVW⟩ := chain_pad hV n
  obtain ⟨α, β, H⟩ := chain_gen hW
  obtain ⟨c, hc⟩ := H p (hVW hpV)
  set m := k + n
  let θ : PIdx m → ℝ := fun x => match x with
    | Sum.inl y => if y.2.1 = 0 then α y.1 y.2.2 else β y.1 y.2.2
    | Sum.inr i => c i
  refine ⟨θ, fun e => ?_⟩
  have : p = (genOut m).map (MvPolynomial.eval θ) := by
    rw [hc, genOut, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Polynomial.map_mul, Polynomial.map_C, gen_map]
    congr 1
    · simp [pOut, hi', θ]
    · refine gen_congr _ _ _ _ m (fun s hs j hj => ?_) i
      simp [pGate, hs, hj, θ]
  rw [this, Polynomial.coeff_map]

lemma covers_bound {m r : ℕ} (h : Covers m r) : r + 1 ≤ m ^ 2 + 4 * m + 2 := by
  by_contra hlt
  push Not at hlt
  rw [← card_PIdx m] at hlt
  let f : Fin (r + 1) → MvPolynomial (PIdx m) ℝ := fun e => (genOut m).coeff e
  have hnot : ¬ AlgebraicIndependent ℝ f := by
    intro hai
    have h1 := hai.lift_cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at h1
    simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le] at h1
    rw [Fintype.card_fin] at h1
    omega
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨G, hG, hG0⟩ := hnot
  have hzero : ∀ p ∈ Computable m, MvPolynomial.eval (fun i : Fin (r + 1) => p.coeff i) G = 0 := by
    intro p hp
    obtain ⟨θ, hθ⟩ := computable_eval hp
    have := congrArg (MvPolynomial.eval θ) hG
    rw [map_zero] at this
    rw [← this]
    simp only [hθ]
    change _ = MvPolynomial.eval θ (MvPolynomial.eval₂ (algebraMap ℝ (MvPolynomial (PIdx m) ℝ)) f G)
    rw [MvPolynomial.hom_eval₂]
    have hid : (MvPolynomial.eval θ).comp (algebraMap ℝ (MvPolynomial (PIdx m) ℝ)) = RingHom.id ℝ := by
      ext x
      simp
    rw [hid]
    rfl
  let Z : Set (EuclideanSpace ℝ (Fin (r + 1))) := {v | MvPolynomial.eval (fun i => v i) G = 0}
  have hZ : IsClosed Z := by
    refine isClosed_eq ?_ continuous_const
    exact (MvPolynomial.continuous_eval G).comp (by fun_prop)
  have hsub : coeffVec r '' PolyDeg r ⊆ Z := by
    refine h.trans (hZ.closure_subset_iff.2 ?_)
    rintro _ ⟨p, ⟨hp, _⟩, rfl⟩
    exact hzero p hp
  have hall : ∀ v : Fin (r + 1) → ℝ, MvPolynomial.eval v (G * MvPolynomial.X (Fin.last r)) = 0 := by
    intro v
    rw [map_mul, MvPolynomial.eval_X]
    by_cases hv : v (Fin.last r) = 0
    · rw [hv, mul_zero]
    · let p : ℝ[X] := ∑ i : Fin (r + 1), Polynomial.C (v i) * X ^ (i : ℕ)
      have hc : ∀ i : Fin (r + 1), p.coeff i = v i := by
        intro i
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
          simp [this]
        · simp
      have hdeg : p.degree = (r : WithBot ℕ) := by
        refine le_antisymm ?_ ?_
        · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
          refine (Polynomial.degree_C_mul_X_pow_le _ _).trans ?_
          exact_mod_cast Nat.lt_succ_iff.1 i.2
        · refine Polynomial.le_degree_of_ne_zero ?_
          have := hc (Fin.last r)
          rw [Fin.val_last] at this
          rwa [this]
      have := hsub ⟨p, hdeg, rfl⟩
      have h2 : MvPolynomial.eval (fun i : Fin (r + 1) => p.coeff i) G = 0 := this
      simp only [hc] at h2
      rw [h2, zero_mul]
  have : G * MvPolynomial.X (Fin.last r) = 0 := MvPolynomial.funext (fun v => by rw [hall v, map_zero])
  rcases mul_eq_zero.1 this with h | h
  · exact hG0 h
  · exact MvPolynomial.X_ne_zero _ h

end Upper
/-! ### The cost of the building blocks -/

/-- `Ext n V W`: `W` is obtained from `V` by `n` further multiplications. -/
inductive Ext : ℕ → Submodule ℝ ℝ[X] → Submodule ℝ ℝ[X] → Prop
  | refl (V : Submodule ℝ ℝ[X]) : Ext 0 V V
  | step {n : ℕ} {V W : Submodule ℝ ℝ[X]} {L R : ℝ[X]} :
      Ext n V W → L ∈ W → R ∈ W → Ext (n + 1) V (W ⊔ Submodule.span ℝ {L * R})

lemma Ext.le {n : ℕ} {V W : Submodule ℝ ℝ[X]} (h : Ext n V W) : V ≤ W := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ ih => exact ih.trans le_sup_left

lemma Ext.trans {n k : ℕ} {U V W : Submodule ℝ ℝ[X]} (h : Ext n U V) (h' : Ext k V W) :
    Ext (n + k) U W := by
  induction h' with
  | refl => exact h
  | step _ hL hR ih => exact Ext.step (ih h) hL hR

lemma Ext.chain {m n : ℕ} {V W : Submodule ℝ ℝ[X]} (h : Ext n V W) (hV : Chain m V) :
    Chain (m + n) W := by
  induction h with
  | refl => exact hV
  | step _ hL hR ih => exact Chain.mul (ih hV) hL hR

lemma ext_mul {V : Submodule ℝ ℝ[X]} {L R : ℝ[X]} (hL : L ∈ V) (hR : R ∈ V) :
    ∃ W, Ext 1 V W ∧ L * R ∈ W :=
  ⟨_, Ext.step (Ext.refl V) hL hR, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩

/-- `n` products of already available polynomials. -/
lemma ext_many (n : ℕ) {V : Submodule ℝ ℝ[X]} (L R : ℕ → ℝ[X]) (hL : ∀ i < n, L i ∈ V)
    (hR : ∀ i < n, R i ∈ V) : ∃ W, Ext n V W ∧ ∀ i < n, L i * R i ∈ W := by
  induction n with
  | zero => exact ⟨V, Ext.refl V, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨W, hW, hm⟩ := ih (fun i hi => hL i (by omega)) (fun i hi => hR i (by omega))
    obtain ⟨W', hW', hm'⟩ := ext_mul (hW.le (hL n (by omega))) (hW.le (hR n (by omega)))
    refine ⟨W', hW.trans hW', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact hW'.le (hm i h)
    · exact hm'

/-- Powers `y^k`, `k ≤ n`, using `n` products. -/
lemma ext_pow (n : ℕ) {V : Submodule ℝ ℝ[X]} {y : ℝ[X]} (h1 : (1 : ℝ[X]) ∈ V) (hy : y ∈ V) :
    ∃ W, Ext n V W ∧ ∀ k ≤ n, y ^ k ∈ W := by
  induction n with
  | zero => exact ⟨V, Ext.refl V, fun k hk => by rw [Nat.le_zero.1 hk, pow_zero]; exact h1⟩
  | succ n ih =>
    obtain ⟨W, hW, hm⟩ := ih
    obtain ⟨W', hW', hm'⟩ := ext_mul (hm n le_rfl) (hW.le hy)
    refine ⟨W', hW.trans hW', fun k hk => ?_⟩
    rcases Nat.le_succ_iff.1 hk with h | rfl
    · exact hW'.le (hm k h)
    · rw [pow_succ]; exact hm'

/-- Horner's rule with `n` products. -/
lemma ext_horner (n : ℕ) : ∀ {V : Submodule ℝ ℝ[X]} {y z : ℝ[X]} {h : ℕ → ℝ[X]}, y ∈ V → z ∈ V →
    (∀ i < n, h i ∈ V) →
    ∃ W, Ext n V W ∧ y ^ n * z + ∑ i ∈ Finset.range n, y ^ i * h i ∈ W := by
  induction n with
  | zero => intro V y z h _ hz _; exact ⟨V, Ext.refl V, by simpa using hz⟩
  | succ n ih =>
    intro V y z h hy hz hh
    obtain ⟨W, hW, hm⟩ := ext_mul hy hz
    obtain ⟨W', hW', hm'⟩ := ih (z := y * z + h n) (hW.le hy)
      (W.add_mem hm (hW.le (hh n (by omega)))) (fun i hi => hW.le (hh i (by omega)))
    refine ⟨W', by simpa [add_comm] using hW.trans hW', ?_⟩
    rw [Finset.sum_range_succ]
    convert hm' using 1
    ring

/-- The geometric sum with `q²` terms, using `3q+1` products. -/
lemma ext_geom (q : ℕ) {V : Submodule ℝ ℝ[X]} {z : ℝ[X]} (h1 : (1 : ℝ[X]) ∈ V) (hz : z ∈ V) :
    ∃ W, Ext (q + (q + (q + 1))) V W ∧ ∑ i ∈ Finset.range (q * q), z ^ i ∈ W := by
  obtain ⟨W1, e1, m1⟩ := ext_horner q (h := fun _ => 1) hz V.zero_mem (fun _ _ => h1)
  simp only [mul_zero, zero_add, mul_one] at m1
  obtain ⟨W2, e2, m2⟩ := ext_pow q (e1.le h1) (e1.le hz)
  have e12 := e1.trans e2
  obtain ⟨W3, e3, m3⟩ := ext_horner q (h := fun _ => 1) (m2 q le_rfl) W2.zero_mem
    (fun _ _ => e12.le h1)
  simp only [mul_zero, zero_add, mul_one] at m3
  obtain ⟨W4, e4, m4⟩ := ext_mul (e3.le (e2.le m1)) m3
  refine ⟨W4, e1.trans (e2.trans (e3.trans e4)), ?_⟩
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range (q * n), z ^ i =
      (∑ i ∈ Finset.range q, z ^ i) * ∑ i ∈ Finset.range n, (z ^ q) ^ i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add, Finset.sum_mul _ _ ((z ^ q) ^ n)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  rw [key q]
  exact m4

/-! ### The program -/

/-- Parameters: kind (`0`: left factor, `1`: right factor, `2`: Horner block, `3`: top block),
stage, block, basis index. -/
abbrev Par := ℕ → ℕ → ℕ → ℕ → ℝ

/-- `B a ε p s k` for `k < (s+1)a` is the basis of available polynomials after stage `s`. -/
noncomputable def B (a : ℕ) (ε : ℝ) (p : Par) : ℕ → ℕ → ℝ[X]
  | 0, k => X ^ k
  | s + 1, k => if k < (s + 1) * a then B a ε p s k else
      ((X ^ a) ^ (s + 1) + ε • B a ε p s (s * a + (k - (s + 1) * a)) +
        ∑ j ∈ Finset.range ((s + 1) * a), p 0 s (k - (s + 1) * a) j • B a ε p s j) *
      ((X ^ a) ^ (2 * (s + 1)) + X ^ (k - (s + 1) * a) +
        ∑ j ∈ Finset.range ((s + 1) * a), p 1 s (k - (s + 1) * a) j • B a ε p s j) -
      (X ^ a) ^ (3 * (s + 1))

/-- Stage `s` is computed with `s*a` products. -/
lemma ext_stage (a : ℕ) (_ha : 0 < a) (ε : ℝ) (p : Par) (r N : ℕ) (hN : 3 * r ≤ N)
    {V : Submodule ℝ ℝ[X]} (hx : ∀ k ≤ a, (X : ℝ[X]) ^ k ∈ V) (hw : ∀ k ≤ N, ((X : ℝ[X]) ^ a) ^ k ∈ V) :
    ∀ s ≤ r, ∃ W, Ext (s * a) V W ∧ ∀ k < (s + 1) * a, B a ε p s k ∈ W := by
  intro s
  induction s with
  | zero => exact fun _ => ⟨V, by simpa using Ext.refl V, fun k hk => hx k (by omega)⟩
  | succ s ih =>
    intro hs
    obtain ⟨W, eW, mW⟩ := ih (by omega)
    obtain ⟨W', eW', mW'⟩ := ext_many a (V := W)
      (fun i => (X ^ a) ^ (s + 1) + ε • B a ε p s (s * a + i) +
        ∑ j ∈ Finset.range ((s + 1) * a), p 0 s i j • B a ε p s j)
      (fun i => (X ^ a) ^ (2 * (s + 1)) + X ^ i +
        ∑ j ∈ Finset.range ((s + 1) * a), p 1 s i j • B a ε p s j)
      (fun i hi => W.add_mem (W.add_mem (eW.le (hw _ (by omega)))
        (W.smul_mem _ (mW _ (by rw [add_mul, one_mul]; omega))))
        (W.sum_mem fun j hj => W.smul_mem _ (mW _ (Finset.mem_range.1 hj))))
      (fun i hi => W.add_mem (W.add_mem (eW.le (hw _ (by omega)))
        (eW.le (hx _ hi.le)))
        (W.sum_mem fun j hj => W.smul_mem _ (mW _ (Finset.mem_range.1 hj))))
    refine ⟨W', by simpa [add_mul] using eW.trans eW', fun k hk => ?_⟩
    simp only [B]
    split_ifs with h
    · exact eW'.le (mW k h)
    · refine W'.sub_mem (mW' (k - (s + 1) * a) ?_) (eW'.le (eW.le (hw _ (by omega))))
      rw [add_mul (s + 1) 1 a, one_mul] at hk
      omega

/-- the block polynomial -/
noncomputable def blk (a r : ℕ) (ε : ℝ) (p : Par) (i : ℕ) : ℝ[X] :=
  B a ε p r (r * a + i) + ∑ k ∈ Finset.range ((r + 1) * a), p 2 0 i k • B a ε p r k

noncomputable def out (a r cK : ℕ) (ε : ℝ) (p : Par) : ℝ[X] :=
  ∑ i ∈ Finset.range a, ((X ^ a) ^ cK) ^ i * blk a r ε p i

noncomputable def top (a D : ℕ) (p : Par) : ℝ[X] :=
  (X ^ a) ^ D * 1 + ∑ j ∈ Finset.range D, (X ^ a) ^ j * ∑ k ∈ Finset.range a, p 3 0 j k • X ^ k

/-- The output of the program, normalised so that the base parameter gives `X^(a(cK a + D))`. -/
noncomputable def F (a r cK D : ℕ) (ε : ℝ) (p : Par) : ℝ[X] :=
  ((X ^ a) ^ cK) ^ a * top a D p + out a r cK ε p - out a r cK ε 0

lemma ext_main (a : ℕ) (ha : 0 < a) (ε : ℝ) (p : Par) (r cK D N : ℕ) (hN : 3 * r ≤ N) (hK : cK ≤ N)
    {V : Submodule ℝ ℝ[X]} (hx : ∀ k ≤ a, (X : ℝ[X]) ^ k ∈ V) (hw : ∀ k ≤ N, ((X : ℝ[X]) ^ a) ^ k ∈ V) :
    ∃ W, Ext (r * a + (D + a)) V W ∧
      ((X ^ a) ^ cK) ^ a * top a D p + out a r cK ε p ∈ W := by
  obtain ⟨W, eW, mW⟩ := ext_stage a ha ε p r N hN hx hw r le_rfl
  obtain ⟨W1, e1, m1⟩ := ext_horner D (V := W) (y := X ^ a) (z := 1)
    (h := fun j => ∑ k ∈ Finset.range a, p 3 0 j k • X ^ k)
    (eW.le (hx a le_rfl)) (eW.le (by simpa using hx 0 (by omega)))
    (fun j _ => W.sum_mem fun k hk => W.smul_mem _ (eW.le (hx k (Finset.mem_range.1 hk).le)))
  obtain ⟨W2, e2, m2⟩ := ext_horner a (V := W1) (y := (X ^ a) ^ cK) (z := top a D p)
    (h := blk a r ε p) (e1.le (eW.le (hw cK hK))) m1
    (fun i hi => e1.le (W.add_mem (mW _ (by rw [add_mul, one_mul]; omega))
      (W.sum_mem fun k hk => W.smul_mem _ (mW k (Finset.mem_range.1 hk)))))
  exact ⟨W2, eW.trans (e1.trans e2), m2⟩

/-! ### The base value is cheap -/

/-- a bivariate model of the base values: `B a ε 0 s (s a + i) = BB(w = X^a, z = X^i)` -/
noncomputable def BB (ε : ℝ) : ℕ → Polynomial ℝ[X]
  | 0 => X
  | s + 1 => (C (X ^ (s + 1)) + C (C ε) * BB ε s) * (C (X ^ (2 * (s + 1))) + X) -
      C (X ^ (3 * (s + 1)))

lemma B_base (a : ℕ) (ε : ℝ) (s : ℕ) : ∀ i < a, B a ε 0 s (s * a + i) =
    (BB ε s).eval₂ (expand ℝ a : ℝ[X] →ₐ[ℝ] ℝ[X]).toRingHom (X ^ i) := by
  induction s with
  | zero => intro i _; simp [B, BB]
  | succ s ih =>
    intro i hi
    have h1 : ¬ ((s + 1) * a + i < (s + 1) * a) := by omega
    have h2 : (s + 1) * a + i - (s + 1) * a = i := by omega
    simp only [B, h1, ite_false, h2, ih i hi, BB, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero, eval₂_sub, eval₂_mul, eval₂_add, eval₂_C, eval₂_X]
    simp [smul_eq_C_mul]

lemma BB_natDegree (ε : ℝ) (s : ℕ) : (BB ε s).natDegree ≤ s + 1 := by
  induction s with
  | zero => simp [BB]
  | succ s ih =>
    simp only [BB]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_mul_le.trans ?_
    have h1 : (C (X ^ (s + 1)) + C (C ε) * BB ε s : Polynomial ℝ[X]).natDegree ≤ s + 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans ih))
    have h2 : (C (X ^ (2 * (s + 1))) + X : Polynomial ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
    omega

lemma BB_coeff_natDegree (ε : ℝ) (s : ℕ) : ∀ h, ((BB ε s).coeff h).natDegree ≤ 3 * s * (s + 1) := by
  induction s with
  | zero =>
    intro h
    simp only [BB, coeff_X]
    split_ifs <;> simp
  | succ s ih =>
    have hP : ∀ h, ((C (X ^ (s + 1)) + C (C ε) * BB ε s : Polynomial ℝ[X]).coeff h).natDegree ≤
        3 * s * (s + 1) + (s + 1) := by
      intro h
      rw [coeff_add, coeff_C_mul]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [coeff_C]; split_ifs
        · rw [natDegree_X_pow]; omega
        · simp
      · exact (natDegree_C_mul_le _ _).trans ((ih h).trans (by omega))
    have hm : 3 * (s + 1) * (s + 1 + 1) = 3 * s * (s + 1) + 6 * (s + 1) := by ring
    intro h
    simp only [BB]
    rw [coeff_sub, mul_add, coeff_add, coeff_mul_C]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      have := hP h
      omega
    · cases h with
      | zero => simp
      | succ h => rw [coeff_mul_X]; have := hP h; omega
    · rw [coeff_C]; split_ifs
      · rw [natDegree_X_pow]; omega
      · simp

/-- The fixed polynomial `out 0` costs only `O_r(√a)` products when `a = q²`. -/
lemma ext_base (q : ℕ) (_hq : 0 < q) (ε : ℝ) (r cK N : ℕ) (hN : 3 * r * (r + 1) ≤ N) (hK : cK ≤ N)
    (hr : r + 1 ≤ N)
    {V : Submodule ℝ ℝ[X]} (hx : ∀ k ≤ N, (X : ℝ[X]) ^ k ∈ V)
    (hw : ∀ k ≤ N, ((X : ℝ[X]) ^ (q * q)) ^ k ∈ V) :
    ∃ W, Ext ((r + 2) * (3 * q + 3)) V W ∧ out (q * q) r cK ε 0 ∈ W := by
  set a := q * q with ha
  set φ : ℝ[X] →+* ℝ[X] := (expand ℝ a : ℝ[X] →ₐ[ℝ] ℝ[X]).toRingHom with hφ
  set y : ℝ[X] := (X ^ a) ^ cK with hy
  have hout : out a r cK ε 0 = ∑ h ∈ Finset.range (r + 2),
      φ ((BB ε r).coeff h) * ∑ i ∈ Finset.range a, (y * X ^ h) ^ i := by
    have : ∀ i ∈ Finset.range a, y ^ i * blk a r ε 0 i =
        ∑ h ∈ Finset.range (r + 2), φ ((BB ε r).coeff h) * (y * X ^ h) ^ i := by
      intro i hi
      rw [blk, B_base a ε r i (Finset.mem_range.1 hi), eval₂_eq_sum_range' φ
        (Nat.lt_succ_of_le (BB_natDegree ε r))]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    rw [out, Finset.sum_congr rfl this, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h1 : (1 : ℝ[X]) ∈ V := by simpa using hx 0 (by omega)
  have hcoef : ∀ h, φ ((BB ε r).coeff h) ∈ V := by
    intro h
    have : φ ((BB ε r).coeff h) = ∑ k ∈ Finset.range (N + 1),
        ((BB ε r).coeff h).coeff k • ((X : ℝ[X]) ^ a) ^ k := by
      show expand ℝ a ((BB ε r).coeff h) = _
      rw [expand_eq_comp_X_pow, comp, eval₂_eq_sum_range' C
        (Nat.lt_succ_of_le ((BB_coeff_natDegree ε r h).trans hN))]
      simp only [smul_eq_C_mul]
    rw [this]
    exact V.sum_mem fun k hk => V.smul_mem _ (hw k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  rw [hout]
  have main : ∀ n ≤ r + 2, ∃ W, Ext (n * (3 * q + 3)) V W ∧ ∑ h ∈ Finset.range n,
      φ ((BB ε r).coeff h) * ∑ i ∈ Finset.range a, (y * X ^ h) ^ i ∈ W := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨V, by simpa using Ext.refl V, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨W, eW, mW⟩ := ih (by omega)
      obtain ⟨W1, e1, m1⟩ := ext_mul (eW.le (hw cK hK)) (eW.le (hx n (by omega)))
      obtain ⟨W2, e2, m2⟩ := ext_geom q (e1.le (eW.le h1)) m1
      obtain ⟨W3, e3, m3⟩ := ext_mul (e2.le (e1.le (eW.le (hcoef n)))) m2
      refine ⟨W3, ?_, ?_⟩
      · have := eW.trans (e1.trans (e2.trans e3))
        convert this using 1
        ring
      · rw [Finset.sum_range_succ]
        exact W3.add_mem (e3.le (e2.le (e1.le mW))) m3
  exact main (r + 2) le_rfl

/-- Total cost of the program. -/
lemma F_computable (q : ℕ) (hq : 0 < q) (ε : ℝ) (p : Par) (r cK D N : ℕ)
    (hN : 3 * r * (r + 1) ≤ N) (hN' : 3 * r ≤ N) (hK : cK ≤ N) (hr : r + 1 ≤ N) :
    F (q * q) r cK D ε p ∈ Computable ((r + 2) * (q * q) + (r + 2) * (3 * q + 3) + 2 * N + D) := by
  obtain ⟨W0, e0, m0⟩ := ext_pow (N + q * q) (V := Submodule.span ℝ {1, X}) (y := X)
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  obtain ⟨W1, e1, m1⟩ := ext_pow N (V := W0) (y := X ^ (q * q)) (by simpa using m0 0 (by omega))
    (m0 (q * q) (by omega))
  obtain ⟨W2, e2, m2⟩ := ext_main (q * q) (Nat.mul_pos hq hq) ε p r cK D N hN' hK (V := W1)
    (fun k hk => e1.le (m0 k (by omega))) m1
  obtain ⟨W3, e3, m3⟩ := ext_base q hq ε r cK N hN hK hr (V := W2)
    (fun k hk => e2.le (e1.le (m0 k (by omega)))) (fun k hk => e2.le (m1 k hk))
  have e := e0.trans (e1.trans (e2.trans e3))
  refine ⟨_, ?_, W3, e.chain Chain.base, W3.sub_mem (e3.le m2) m3⟩
  have : (r + 2) * (q * q) = r * (q * q) + 2 * (q * q) := by ring
  omega
/-! ### Degree bounds -/

/-- degree bound (in units of `a`) for the basis after stage `s` -/
def Ds : ℕ → ℕ
  | 0 => 1
  | s + 1 => 2 * Ds s + 3 * (s + 1)

lemma natDegree_w (a n : ℕ) : (((X : ℝ[X]) ^ a) ^ n).natDegree = a * n := by
  rw [← pow_mul, natDegree_X_pow]

lemma B_natDegree (a : ℕ) (ε : ℝ) (p : Par) (s : ℕ) :
    ∀ k < (s + 1) * a, (B a ε p s k).natDegree ≤ Ds s * a := by
  induction s with
  | zero =>
    intro k hk
    simp only [B, natDegree_X_pow, Ds]
    omega
  | succ s ih =>
    intro k hk
    have e1 : (s + 1 + 1) * a = (s + 1) * a + a := by ring
    have e2 : Ds (s + 1) * a = Ds s * a + Ds s * a + (s + 1) * a + (s + 1) * a + (s + 1) * a := by
      simp only [Ds]; ring
    have e3 : (s + 1) * a = s * a + a := by ring
    simp only [B]
    split_ifs with h
    · exact (ih k h).trans (by omega)
    · have hsum : ∀ c : ℕ → ℝ, (∑ j ∈ Finset.range ((s + 1) * a),
          c j • B a ε p s j).natDegree ≤ Ds s * a := fun c =>
        natDegree_sum_le_of_forall_le _ _ fun j hj =>
          (natDegree_smul_le _ _).trans (ih j (Finset.mem_range.1 hj))
      have hL : ((X ^ a) ^ (s + 1) + ε • B a ε p s (s * a + (k - (s + 1) * a)) +
          ∑ j ∈ Finset.range ((s + 1) * a), p 0 s (k - (s + 1) * a) j • B a ε p s j).natDegree ≤
          Ds s * a + (s + 1) * a := by
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
        · rw [natDegree_w, mul_comm]; omega
        · exact (natDegree_smul_le _ _).trans ((ih _ (by omega)).trans (by omega))
        · exact (hsum _).trans (by omega)
      have hR : ((X ^ a) ^ (2 * (s + 1)) + X ^ (k - (s + 1) * a) +
          ∑ j ∈ Finset.range ((s + 1) * a), p 1 s (k - (s + 1) * a) j • B a ε p s j).natDegree ≤
          Ds s * a + (s + 1) * a + (s + 1) * a := by
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
        · rw [natDegree_w]
          have : a * (2 * (s + 1)) = (s + 1) * a + (s + 1) * a := by ring
          omega
        · rw [natDegree_X_pow]; omega
        · exact (hsum _).trans (by omega)
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
      · omega
      · rw [natDegree_w]
        have : a * (3 * (s + 1)) = (s + 1) * a + (s + 1) * a + (s + 1) * a := by ring
        omega

lemma mem_degLT {n : ℕ} {p : ℝ[X]} (h : p.natDegree < n) : p ∈ degreeLT ℝ n :=
  mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast h))

lemma out_mem (a r cK : ℕ) (hK : 0 < cK) (ε : ℝ) (p : Par) :
    out a r cK ε p ∈ degreeLT ℝ (a * (cK * a + Ds r)) := by
  refine Submodule.sum_mem _ fun i hi => mem_degLT ?_
  have hi' := Finset.mem_range.1 hi
  have hb : (blk a r ε p i).natDegree ≤ Ds r * a := by
    refine (natDegree_add_le _ _).trans (max_le (B_natDegree a ε p r _ ?_) ?_)
    · rw [add_mul, one_mul]; omega
    · exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
        (natDegree_smul_le _ _).trans (B_natDegree a ε p r k (Finset.mem_range.1 hk))
  have h1 : ((((X : ℝ[X]) ^ a) ^ cK) ^ i).natDegree = a * cK * i := by
    rw [← pow_mul, natDegree_w, mul_assoc]
  have h2 : a * cK * i < a * cK * a :=
    Nat.mul_lt_mul_of_pos_left hi' (Nat.mul_pos (by omega) hK)
  have h3 : a * (cK * a + Ds r) = a * cK * a + Ds r * a := by ring
  refine natDegree_mul_le.trans_lt ?_
  omega

lemma top_mem (a D cK : ℕ) (p : Par) :
    ((X ^ a) ^ cK) ^ a * top a D p - X ^ (a * (cK * a + D)) ∈ degreeLT ℝ (a * (cK * a + D)) := by
  have : ((X ^ a) ^ cK) ^ a * top a D p - X ^ (a * (cK * a + D)) =
      ∑ j ∈ Finset.range D, ∑ k ∈ Finset.range a, p 3 0 j k • (X : ℝ[X]) ^ (a * cK * a + a * j + k) := by
    rw [top, mul_add, mul_one]
    have : (((X : ℝ[X]) ^ a) ^ cK) ^ a * (X ^ a) ^ D = X ^ (a * (cK * a + D)) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [this, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, mul_smul_comm, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    congr 1
    ring
  rw [this]
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (mem_degLT ?_)
  rw [natDegree_X_pow]
  have hj' := Finset.mem_range.1 hj
  have hk' := Finset.mem_range.1 hk
  have h1 : a * (j + 1) ≤ a * D := Nat.mul_le_mul_left a hj'
  have h2 : a * (cK * a + D) = a * cK * a + a * D := by ring
  rw [h2, Nat.mul_succ] at *
  omega

lemma F_mem (a r cK : ℕ) (hK : 0 < cK) (ε : ℝ) (p : Par) :
    F a r cK (Ds r) ε p - X ^ (a * (cK * a + Ds r)) ∈ degreeLT ℝ (a * (cK * a + Ds r)) := by
  have : F a r cK (Ds r) ε p - X ^ (a * (cK * a + Ds r)) =
      (((X ^ a) ^ cK) ^ a * top a (Ds r) p - X ^ (a * (cK * a + Ds r))) +
      (out a r cK ε p - out a r cK ε 0) := by rw [F]; ring
  rw [this]
  exact Submodule.add_mem _ (top_mem _ _ _ _)
    (Submodule.sub_mem _ (out_mem _ _ _ hK _ _) (out_mem _ _ _ hK _ _))

lemma F_zero (a r cK D : ℕ) (ε : ℝ) : F a r cK D ε 0 = X ^ (a * (cK * a + D)) := by
  rw [F, add_sub_cancel_right, top]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_zero, add_zero, mul_one]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

/-! ### Calculus: coefficientwise strict differentiability at the base point -/

section Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Φ'` is the strict derivative of `Φ` at `0`, coefficient by coefficient. -/
def HD (Φ : E → ℝ[X]) (Φ' : E →ₗ[ℝ] ℝ[X]) : Prop :=
  ∀ n, HasStrictFDerivAt (fun e => (Φ e).coeff n)
    (LinearMap.toContinuousLinearMap ((lcoeff ℝ n).comp Φ')) 0

lemma HD.congr {Φ : E → ℝ[X]} {Φ' Ψ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (e : Φ' = Ψ') : HD Φ Ψ' := e ▸ h

lemma HD.const (p : ℝ[X]) : HD (fun _ : E => p) 0 := fun n => by
  refine (hasStrictFDerivAt_const (p.coeff n) (0 : E)).congr_fderiv ?_
  ext e; simp

lemma HD.add {Φ Ψ : E → ℝ[X]} {Φ' Ψ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (h' : HD Ψ Ψ') :
    HD (fun e => Φ e + Ψ e) (Φ' + Ψ') := fun n => by
  simp only [coeff_add]
  refine ((h n).fun_add (h' n)).congr_fderiv ?_
  ext e; simp

lemma HD.sub_const {Φ : E → ℝ[X]} {Φ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (p : ℝ[X]) :
    HD (fun e => Φ e - p) Φ' := fun n => by
  simp only [coeff_sub]
  exact (h n).sub_const _

lemma HD.const_smul {Φ : E → ℝ[X]} {Φ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (c : ℝ) :
    HD (fun e => c • Φ e) (c • Φ') := fun n => by
  have e : ∀ p : ℝ[X], (c • p).coeff n = c • p.coeff n := fun p => by
    rw [smul_eq_C_mul, coeff_C_mul, smul_eq_mul]
  simp only [e]
  refine ((h n).fun_const_smul c).congr_fderiv ?_
  ext e; simp

lemma HD.mul {Φ Ψ : E → ℝ[X]} {Φ' Ψ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (h' : HD Ψ Ψ') :
    HD (fun e => Φ e * Ψ e)
      ((LinearMap.mulRight ℝ (Ψ 0)).comp Φ' + (LinearMap.mulLeft ℝ (Φ 0)).comp Ψ') := fun n => by
  simp only [coeff_mul]
  have key : HasStrictFDerivAt
      (fun e => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (Φ e).coeff x.1 * (Ψ e).coeff x.2)
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((Φ 0).coeff x.1 • LinearMap.toContinuousLinearMap ((lcoeff ℝ x.2).comp Ψ') +
          (Ψ 0).coeff x.2 • LinearMap.toContinuousLinearMap ((lcoeff ℝ x.1).comp Φ'))) (0 : E) :=
    HasStrictFDerivAt.fun_sum fun (x : ℕ × ℕ) _ => (h x.1).fun_mul (h' x.2)
  refine key.congr_fderiv ?_
  ext e
  simp [coeff_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma HD.sum {ι : Type} (s : Finset ι) {Φ : ι → E → ℝ[X]} {Φ' : ι → (E →ₗ[ℝ] ℝ[X])}
    (h : ∀ i ∈ s, HD (Φ i) (Φ' i)) : HD (fun e => ∑ i ∈ s, Φ i e) (∑ i ∈ s, Φ' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HD.const (E := E) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma HD.lin_smul {Φ : E → ℝ[X]} {Φ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (c : E →ₗ[ℝ] ℝ) :
    HD (fun e => c e • Φ e) (c.smulRight (Φ 0)) := fun n => by
  simp only [smul_eq_C_mul, coeff_C_mul]
  have hc : HasStrictFDerivAt (fun e => c e) (LinearMap.toContinuousLinearMap c) (0 : E) :=
    (LinearMap.toContinuousLinearMap c).hasStrictFDerivAt
  refine (hc.fun_mul (h n)).congr_fderiv ?_
  ext e
  simp [mul_comm]

/-- A local surjectivity statement from the inverse function theorem. -/
lemma local_surj {Φ : E → ℝ[X]} {Φ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (n : ℕ) (h0 : Φ 0 = X ^ n)
    (hdeg : ∀ e, Φ e - X ^ n ∈ degreeLT ℝ n)
    (hs : ∀ v : Fin n → ℝ, ∃ e, ∀ i : Fin n, (Φ' e).coeff i = v i) :
    ∃ δ > 0, ∀ q ∈ degreeLT ℝ n, (∀ i < n, |q.coeff i| < δ) → ∃ e, Φ e = X ^ n + q := by
  let G : E → (Fin n → ℝ) := fun e i => (Φ e).coeff i
  let G' : E →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i =>
    LinearMap.toContinuousLinearMap ((lcoeff ℝ (i : ℕ)).comp Φ')
  have hG : HasStrictFDerivAt G G' 0 := hasStrictFDerivAt_pi.2 fun i => h i
  have hG0 : G 0 = 0 := by
    ext i
    simp only [G, h0, coeff_X_pow, Pi.zero_apply]
    rw [ite_eq_right (Nat.ne_of_lt i.2)]
  have hsurj : G'.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨e, he⟩ := hs v
    exact ⟨e, funext fun i => he i⟩
  have hmap := hG.map_nhds_eq_of_surj hsurj
  have hmem : Set.range G ∈ 𝓝 (0 : Fin n → ℝ) := by
    rw [← hG0, ← hmap, ← Set.image_univ]
    exact Filter.image_mem_map Filter.univ_mem
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨δ, hδ, fun q hq hqδ => ?_⟩
  have : (fun i : Fin n => q.coeff i) ∈ Metric.ball (0 : Fin n → ℝ) δ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    exact fun i => hqδ i i.2
  obtain ⟨e, he⟩ := hb this
  refine ⟨e, ?_⟩
  rw [← sub_eq_iff_eq_add']
  ext k
  by_cases hk : k < n
  · have h1 : (Φ e).coeff k = q.coeff k := congrFun he ⟨k, hk⟩
    rw [coeff_sub, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), sub_zero, h1]
  · rw [coeff_eq_zero_of_degree_lt, coeff_eq_zero_of_degree_lt]
    · exact (mem_degreeLT.1 hq).trans_le (by exact_mod_cast not_lt.1 hk)
    · exact (mem_degreeLT.1 (hdeg e)).trans_le (by exact_mod_cast not_lt.1 hk)

end Calculus

/-! ### The derivative of the program -/

/-- coordinate functional on the parameter space -/
def crd (t s i k : ℕ) : Par →ₗ[ℝ] ℝ where
  toFun p := p t s i k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma crd_apply (t s i k : ℕ) (p : Par) : crd t s i k p = p t s i k := rfl

/-- base value of the left factor of block `i` at stage `s+1` -/
noncomputable def L0 (a : ℕ) (ε : ℝ) (s i : ℕ) : ℝ[X] :=
  (X ^ a) ^ (s + 1) + ε • B a ε 0 s (s * a + i)

/-- base value of the right factor of block `i` at stage `s+1` -/
noncomputable def R0 (a s i : ℕ) : ℝ[X] := (X ^ a) ^ (2 * (s + 1)) + X ^ i

noncomputable def dB (a : ℕ) (ε : ℝ) : ℕ → ℕ → (Par →ₗ[ℝ] ℝ[X])
  | 0, _ => 0
  | s + 1, k => if k < (s + 1) * a then dB a ε s k else
      (LinearMap.mulRight ℝ (R0 a s (k - (s + 1) * a))).comp
        (ε • dB a ε s (s * a + (k - (s + 1) * a)) + ∑ j ∈ Finset.range ((s + 1) * a),
          (crd 0 s (k - (s + 1) * a) j).smulRight (B a ε 0 s j)) +
      (LinearMap.mulLeft ℝ (L0 a ε s (k - (s + 1) * a))).comp
        (∑ j ∈ Finset.range ((s + 1) * a),
          (crd 1 s (k - (s + 1) * a) j).smulRight (B a ε 0 s j))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma HD.par_smul {Φ : E → ℝ[X]} {Φ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (ℓ : E →ₗ[ℝ] Par)
    (t s i k : ℕ) :
    HD (fun e => (ℓ e) t s i k • Φ e) (((crd t s i k).smulRight (Φ 0)).comp ℓ) :=
  h.lin_smul ((crd t s i k).comp ℓ)

lemma HD_B (a : ℕ) (ε : ℝ) (ℓ : E →ₗ[ℝ] Par) (s : ℕ) :
    ∀ k, HD (fun e => B a ε (ℓ e) s k) ((dB a ε s k).comp ℓ) := by
  induction s with
  | zero => intro k; simpa [B, dB] using HD.const (E := E) (X ^ k : ℝ[X])
  | succ s ih =>
    intro k
    simp only [B, dB]
    split_ifs with h
    · exact ih k
    · have hsum : ∀ t i, HD (fun e => ∑ j ∈ Finset.range ((s + 1) * a),
          (ℓ e) t s i j • B a ε (ℓ e) s j)
          (∑ j ∈ Finset.range ((s + 1) * a), ((crd t s i j).smulRight (B a ε 0 s j)).comp ℓ) := by
        intro t i
        refine HD.sum _ fun j _ => ?_
        have := (ih j).par_smul ℓ t s i j
        simpa only [map_zero] using this
      have hL := ((HD.const (E := E) (((X : ℝ[X]) ^ a) ^ (s + 1))).add
        ((ih (s * a + (k - (s + 1) * a))).const_smul ε)).add (hsum 0 (k - (s + 1) * a))
      have hR := (HD.const (E := E) (((X : ℝ[X]) ^ a) ^ (2 * (s + 1)) + X ^ (k - (s + 1) * a))).add
        (hsum 1 (k - (s + 1) * a))
      refine ((hL.mul hR).sub_const ((X ^ a) ^ (3 * (s + 1)))).congr ?_
      refine LinearMap.ext fun e => ?_
      simp only [L0, R0, map_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
        zero_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, crd_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]

/-- the derivative of `F` at the base point -/
noncomputable def dF (a r cK D : ℕ) (ε : ℝ) : Par →ₗ[ℝ] ℝ[X] :=
  (LinearMap.mulLeft ℝ (((X ^ a) ^ cK) ^ a)).comp (∑ j ∈ Finset.range D,
    (LinearMap.mulLeft ℝ ((X ^ a) ^ j)).comp (∑ k ∈ Finset.range a,
      (crd 3 0 j k).smulRight ((X : ℝ[X]) ^ k))) +
  ∑ i ∈ Finset.range a, (LinearMap.mulLeft ℝ (((X ^ a) ^ cK) ^ i)).comp
    (dB a ε r (r * a + i) + ∑ k ∈ Finset.range ((r + 1) * a),
      (crd 2 0 i k).smulRight (B a ε 0 r k))

lemma HD.const_mul {Φ : E → ℝ[X]} {Φ' : E →ₗ[ℝ] ℝ[X]} (h : HD Φ Φ') (p : ℝ[X]) :
    HD (fun e => p * Φ e) ((LinearMap.mulLeft ℝ p).comp Φ') := by
  refine ((HD.const (E := E) p).mul h).congr ?_
  simp

lemma HD_F (a r cK D : ℕ) (ε : ℝ) (ℓ : E →ₗ[ℝ] Par) :
    HD (fun e => F a r cK D ε (ℓ e)) ((dF a r cK D ε).comp ℓ) := by
  have htop : HD (fun e => top a D (ℓ e)) (∑ j ∈ Finset.range D,
      (LinearMap.mulLeft ℝ (((X : ℝ[X]) ^ a) ^ j)).comp (∑ k ∈ Finset.range a,
        ((crd 3 0 j k).smulRight ((X : ℝ[X]) ^ k)).comp ℓ)) := by
    have h1 : HD (fun e => ∑ j ∈ Finset.range D, ((X : ℝ[X]) ^ a) ^ j *
        ∑ k ∈ Finset.range a, (ℓ e) 3 0 j k • (X : ℝ[X]) ^ k) _ :=
      HD.sum _ fun j _ => (HD.sum _ fun k _ =>
        (HD.const (E := E) ((X : ℝ[X]) ^ k)).par_smul ℓ 3 0 j k).const_mul (((X : ℝ[X]) ^ a) ^ j)
    refine ((HD.const (E := E) (((X : ℝ[X]) ^ a) ^ D * 1)).add h1).congr ?_
    rw [zero_add]
  have hout : HD (fun e => out a r cK ε (ℓ e)) (∑ i ∈ Finset.range a,
      (LinearMap.mulLeft ℝ ((((X : ℝ[X]) ^ a) ^ cK) ^ i)).comp
      ((dB a ε r (r * a + i)).comp ℓ + ∑ k ∈ Finset.range ((r + 1) * a),
        ((crd 2 0 i k).smulRight (B a ε 0 r k)).comp ℓ)) := by
    refine HD.sum _ fun i _ => HD.const_mul ((HD_B a ε ℓ r _).add (HD.sum _ fun k _ => ?_)) _
    have := (HD_B a ε ℓ r k).par_smul ℓ 2 0 i k
    simpa only [map_zero] using this
  refine (((htop.const_mul ((((X : ℝ[X]) ^ a) ^ cK) ^ a)).add hout).sub_const _).congr ?_
  refine LinearMap.ext fun e => ?_
  simp only [dF, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, crd_apply, LinearMap.mulLeft_apply]

end

/-- a unit parameter vector -/
def sgl (t₀ s₀ i₀ k₀ : ℕ) : Par := fun t s i k =>
  if t = t₀ ∧ s = s₀ ∧ i = i₀ ∧ k = k₀ then 1 else 0

lemma chain_solve (ε : ℝ) (c R U : ℕ → ℝ[X]) (s₀ : ℕ) (h0 : c 0 = 0)
    (hc : ∀ s, c (s + 1) = ε • (R s * c s) + U s) (hU : ∀ s, s ≠ s₀ → U s = 0) :
    ∀ s, c s = if s₀ < s then ε ^ (s - 1 - s₀) • ((∏ t ∈ Finset.Ico (s₀ + 1) s, R t) * U s₀)
      else 0 := by
  intro s
  induction s with
  | zero => simp [h0]
  | succ s ih =>
    rw [hc, ih]
    rcases lt_trichotomy s s₀ with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hU s h.ne]; simp
    · subst h
      rw [ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      simp
    · rw [ite_eq_left h, ite_eq_left (by omega), hU s h.ne', add_zero,
        Finset.prod_Ico_succ_top (by omega), mul_smul_comm, smul_smul, ← pow_succ']
      congr 1
      · congr 1; omega
      · ring

lemma dB_chain (a : ℕ) (ε : ℝ) (p : Par) (i : ℕ) (s : ℕ) :
    dB a ε (s + 1) ((s + 1) * a + i) p = ε • (R0 a s i * dB a ε s (s * a + i) p) +
      (R0 a s i * (∑ j ∈ Finset.range ((s + 1) * a), p 0 s i j • B a ε 0 s j) +
       L0 a ε s i * (∑ j ∈ Finset.range ((s + 1) * a), p 1 s i j • B a ε 0 s j)) := by
  have h1 : ¬ ((s + 1) * a + i < (s + 1) * a) := by omega
  have h2 : (s + 1) * a + i - (s + 1) * a = i := by omega
  simp only [dB, h1, ite_false, h2, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, crd_apply]
  rw [add_mul, smul_mul_assoc, mul_comm (dB a ε s (s * a + i) p), add_assoc,
    mul_comm _ (R0 a s i)]

lemma dF_apply (a r cK D : ℕ) (ε : ℝ) (p : Par) : dF a r cK D ε p =
    ((X ^ a) ^ cK) ^ a * (∑ j ∈ Finset.range D, (X ^ a) ^ j *
      ∑ k ∈ Finset.range a, p 3 0 j k • (X : ℝ[X]) ^ k) +
    ∑ i ∈ Finset.range a, ((X ^ a) ^ cK) ^ i * (dB a ε r (r * a + i) p +
      ∑ k ∈ Finset.range ((r + 1) * a), p 2 0 i k • B a ε 0 r k) := by
  simp only [dF, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, crd_apply, LinearMap.mulLeft_apply]

/-- products of right factors above stage `s` -/
noncomputable def Mon (a r s i : ℕ) : ℝ[X] := ∏ t ∈ Finset.Ico s r, R0 a t i

/-- The three families of tangent vectors. -/
noncomputable def G1 (a r cK : ℕ) (ε : ℝ) (s i k : ℕ) : ℝ[X] :=
  ((X ^ a) ^ cK) ^ i * (Mon a r s i * B a ε 0 s k)
noncomputable def G2 (a r cK : ℕ) (ε : ℝ) (s i k : ℕ) : ℝ[X] :=
  ((X ^ a) ^ cK) ^ i * (Mon a r (s + 1) i * (L0 a ε s i * B a ε 0 s k))
noncomputable def G3 (a cK : ℕ) (j k : ℕ) : ℝ[X] :=
  ((X ^ a) ^ cK) ^ a * ((X ^ a) ^ j * X ^ k)

lemma sgl_sum (t s i n : ℕ) (f : ℕ → ℝ[X]) (t₀ s₀ i₀ k₀ : ℕ) :
    ∑ k ∈ Finset.range n, sgl t₀ s₀ i₀ k₀ t s i k • f k =
      if t = t₀ ∧ s = s₀ ∧ i = i₀ ∧ k₀ < n then f k₀ else 0 := by
  by_cases h : t = t₀ ∧ s = s₀ ∧ i = i₀
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [sgl, Finset.sum_ite_eq']
  · have : ∀ k, sgl t₀ s₀ i₀ k₀ t s i k = 0 := fun k => ite_eq_right (by tauto)
    simp only [this, zero_smul, Finset.sum_const_zero]
    rw [ite_eq_right (by tauto)]

lemma range_dF (a r cK D : ℕ) (ε : ℝ) (hε : ε ≠ 0) :
    (∀ s ≤ r, ∀ i < a, ∀ k < (s + 1) * a, G1 a r cK ε s i k ∈ LinearMap.range (dF a r cK D ε)) ∧
    (∀ s < r, ∀ i < a, ∀ k < (s + 1) * a, G2 a r cK ε s i k ∈ LinearMap.range (dF a r cK D ε)) ∧
    (∀ j < D, ∀ k < a, G3 a cK j k ∈ LinearMap.range (dF a r cK D ε)) := by
  have key : ∀ (t₀ : ℕ), t₀ < 2 → ∀ s₀ < r, ∀ i₀ < a, ∀ k₀ < (s₀ + 1) * a,
      dF a r cK D ε (sgl t₀ s₀ i₀ k₀) = ((X ^ a) ^ cK) ^ i₀ * (ε ^ (r - 1 - s₀) •
        (Mon a r (s₀ + 1) i₀ * (if t₀ = 0 then R0 a s₀ i₀ * B a ε 0 s₀ k₀
          else L0 a ε s₀ i₀ * B a ε 0 s₀ k₀))) := by
    intro t₀ ht s₀ hs i₀ hi k₀ hk
    have hdB : ∀ i, dB a ε r (r * a + i) (sgl t₀ s₀ i₀ k₀) = if i = i₀ then
        ε ^ (r - 1 - s₀) • (Mon a r (s₀ + 1) i₀ * (if t₀ = 0 then R0 a s₀ i₀ * B a ε 0 s₀ k₀
          else L0 a ε s₀ i₀ * B a ε 0 s₀ k₀)) else 0 := by
      intro i
      rw [chain_solve ε (fun s => dB a ε s (s * a + i) (sgl t₀ s₀ i₀ k₀)) (fun s => R0 a s i)
        (fun s => R0 a s i * (∑ j ∈ Finset.range ((s + 1) * a),
            sgl t₀ s₀ i₀ k₀ 0 s i j • B a ε 0 s j) +
          L0 a ε s i * (∑ j ∈ Finset.range ((s + 1) * a),
            sgl t₀ s₀ i₀ k₀ 1 s i j • B a ε 0 s j)) s₀ (by simp [dB])
        (fun s => dB_chain a ε _ i s) ?_ r]
      · rw [ite_eq_left hs]
        simp only [sgl_sum, hk, and_true, true_and]
        by_cases hii : i = i₀
        · subst hii
          have : t₀ = 0 ∨ t₀ = 1 := by omega
          rcases this with rfl | rfl <;> simp [Mon]
        · simp [hii]
      · intro s hss
        simp only [sgl_sum]
        rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
        simp
    rw [dF_apply]
    simp only [hdB, sgl_sum]
    have z3 : ∀ j, (if 3 = t₀ ∧ 0 = s₀ ∧ j = i₀ ∧ k₀ < a then (X : ℝ[X]) ^ k₀ else 0) = 0 :=
      fun j => ite_eq_right (by omega)
    have z2 : ∀ i, (if 2 = t₀ ∧ 0 = s₀ ∧ i = i₀ ∧ k₀ < (r + 1) * a then B a ε 0 r k₀ else 0) = 0 :=
      fun i => ite_eq_right (by omega)
    simp only [z3, z2, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hii; simp [hii]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  have hpow : ∀ n : ℕ, ε ^ n ≠ 0 := fun n => pow_ne_zero n hε
  refine ⟨fun s hs i hi k hk => ?_, fun s hs i hi k hk => ?_, fun j hj k hk => ?_⟩
  · rcases Nat.lt_or_eq_of_le hs with h | rfl
    · refine ⟨(ε ^ (r - 1 - s))⁻¹ • sgl 0 s i k, ?_⟩
      rw [map_smul, key 0 (by norm_num) s h i hi k hk, ite_eq_left rfl, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ (hpow _), one_smul, G1,
        show Mon a r s i = R0 a s i * Mon a r (s + 1) i from Finset.prod_eq_prod_Ico_succ_bot h _]
      ring
    · refine ⟨sgl 2 0 i k, ?_⟩
      have hd : ∀ i', dB a ε s (s * a + i') (sgl 2 0 i k) = 0 := by
        intro i'
        rw [chain_solve ε (fun s => dB a ε s (s * a + i') (sgl 2 0 i k)) (fun s => R0 a s i')
          (fun s => R0 a s i' * (∑ j ∈ Finset.range ((s + 1) * a),
              sgl 2 0 i k 0 s i' j • B a ε 0 s j) +
            L0 a ε s i' * (∑ j ∈ Finset.range ((s + 1) * a),
              sgl 2 0 i k 1 s i' j • B a ε 0 s j)) s (by simp [dB])
          (fun s => dB_chain a ε _ i' s) ?_ s]
        · simp
        · intro t _
          simp only [sgl_sum]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp
      rw [dF_apply]
      have z3 : ∀ j, ∑ l ∈ Finset.range a, sgl 2 0 i k 3 0 j l • (X : ℝ[X]) ^ l = 0 :=
        fun j => by rw [sgl_sum, ite_eq_right (by omega)]
      simp only [hd, z3, mul_zero, Finset.sum_const_zero, zero_add]
      simp only [sgl_sum]
      rw [Finset.sum_eq_single i]
      · simp [G1, Mon, hk]
      · intro i' _ hii; simp [hii]
      · intro h; exact absurd (Finset.mem_range.2 hi) h
  · refine ⟨(ε ^ (r - 1 - s))⁻¹ • sgl 1 s i k, ?_⟩
    rw [map_smul, key 1 (by norm_num) s hs i hi k hk, ite_eq_right (by norm_num), mul_smul_comm,
      smul_smul, inv_mul_cancel₀ (hpow _), one_smul, G2]
  · refine ⟨sgl 3 0 j k, ?_⟩
    have hd : ∀ i', dB a ε r (r * a + i') (sgl 3 0 j k) = 0 := by
      intro i'
      rw [chain_solve ε (fun s => dB a ε s (s * a + i') (sgl 3 0 j k)) (fun s => R0 a s i')
        (fun s => R0 a s i' * (∑ l ∈ Finset.range ((s + 1) * a),
            sgl 3 0 j k 0 s i' l • B a ε 0 s l) +
          L0 a ε s i' * (∑ l ∈ Finset.range ((s + 1) * a),
            sgl 3 0 j k 1 s i' l • B a ε 0 s l)) r (by simp [dB])
        (fun s => dB_chain a ε _ i' s) ?_ r]
      · simp
      · intro t _
        simp only [sgl_sum]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
    rw [dF_apply]
    have z2 : ∀ i, ∑ l ∈ Finset.range ((r + 1) * a), sgl 3 0 j k 2 0 i l • B a ε 0 r l = 0 :=
      fun i => by rw [sgl_sum, ite_eq_right (by omega)]
    simp only [hd, z2, mul_zero, Finset.sum_const_zero, add_zero]
    simp only [sgl_sum]
    rw [Finset.sum_eq_single j]
    · simp [G3, hk]
    · intro i' _ hii; simp [hii]
    · intro h; exact absurd (Finset.mem_range.2 hj) h

/-! ### The tangent vectors span at `ε = 0`, hence for some `ε ≠ 0` -/

lemma B_eps_zero (a s : ℕ) : ∀ k < (s + 1) * a, B a 0 0 s k = X ^ k := by
  induction s with
  | zero => intro k _; rfl
  | succ s ih =>
    intro k hk
    simp only [B]
    split_ifs with h
    · exact ih k h
    · simp only [zero_smul, add_zero, Pi.zero_apply, Finset.sum_const_zero]
      have : (X : ℝ[X]) ^ k = (X ^ a) ^ (s + 1) * X ^ (k - (s + 1) * a) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        rw [mul_comm a]; omega
      rw [this]
      ring

lemma R0_monic (a s i : ℕ) (hi : i < a) :
    (R0 a s i).Monic ∧ (R0 a s i).natDegree = 2 * (s + 1) * a := by
  have hlt : (X ^ i : ℝ[X]).degree < ((2 * (s + 1) * a : ℕ) : WithBot ℕ) := by
    rw [degree_X_pow]
    have : a ≤ 2 * (s + 1) * a := Nat.le_mul_of_pos_left a (by omega)
    exact_mod_cast hi.trans_le this
  have : R0 a s i = X ^ (2 * (s + 1) * a) + X ^ i := by
    rw [R0, ← pow_mul, mul_comm a]
  rw [this]
  refine ⟨monic_X_pow_add hlt, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow (2 * (s + 1) * a)]; exact hlt),
    natDegree_X_pow]

/-- the degree of `Mon` -/
def om (a r s : ℕ) : ℕ := ∑ t ∈ Finset.Ico s r, 2 * (t + 1) * a

lemma Mon_monic (a r s i : ℕ) (hi : i < a) :
    (Mon a r s i).Monic ∧ (Mon a r s i).natDegree = om a r s := by
  refine ⟨monic_prod_of_monic _ _ fun t _ => (R0_monic a t i hi).1, ?_⟩
  rw [Mon, natDegree_prod_of_monic _ _ fun t _ => (R0_monic a t i hi).1]
  exact Finset.sum_congr rfl fun t _ => (R0_monic a t i hi).2

lemma om_zero (a r : ℕ) : om a r 0 + a = (r * (r + 1) + 1) * a := by
  induction r with
  | zero => simp [om]
  | succ r ih =>
    rw [om, Finset.sum_Ico_succ_top (by omega)]
    rw [om] at ih
    have : ∑ t ∈ Finset.Ico 0 r, 2 * (t + 1) * a + 2 * (r + 1) * a + a =
      (∑ t ∈ Finset.Ico 0 r, 2 * (t + 1) * a + a) + 2 * (r + 1) * a := by ring
    rw [this, ih]; ring

/-- a monic multiple of all low powers extends a full degree range -/
lemma shift {T : Submodule ℝ ℝ[X]} {Q : ℝ[X]} (hQ : Q.Monic) {w n : ℕ} (hw : Q.natDegree = w)
    (h : degreeLT ℝ w ≤ T) (hm : ∀ k < n, Q * X ^ k ∈ T) : degreeLT ℝ (w + n) ≤ T := by
  intro p hp
  rw [← modByMonic_add_div p Q]
  refine T.add_mem (h ?_) ?_
  · rw [mem_degreeLT]
    refine (degree_modByMonic_lt p hQ).trans_le ?_
    rw [degree_eq_natDegree hQ.ne_zero, hw]
  · have hn : (p /ₘ Q).natDegree < n ∨ p /ₘ Q = 0 := by
      by_cases h0 : p /ₘ Q = 0
      · exact Or.inr h0
      · left
        have hp0 : p ≠ 0 := by rintro rfl; simp at h0
        have hlt : p.natDegree < w + n := by
          have := mem_degreeLT.1 hp
          rw [degree_eq_natDegree hp0] at this
          exact_mod_cast this
        rw [natDegree_divByMonic p hQ, hw]
        have : ¬ p.natDegree < w := fun hlt' => h0 ((divByMonic_eq_zero_iff hQ).2 (by
          rw [degree_eq_natDegree hp0, degree_eq_natDegree hQ.ne_zero, hw]; exact_mod_cast hlt'))
        omega
    rcases hn with hn | hn
    · rw [as_sum_range' _ _ hn, Finset.mul_sum]
      refine T.sum_mem fun k hk => ?_
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm]
      exact T.smul_mem _ (hm k (Finset.mem_range.1 hk))
    · rw [hn, mul_zero]; exact T.zero_mem

/-- all tangent vectors, as one family -/
noncomputable def GG (a r cK D : ℕ) (ε : ℝ) : ℕ × ℕ × ℕ × ℕ → ℝ[X] := fun x =>
  if x.1 = 0 then (if x.2.1 ≤ r ∧ x.2.2.1 < a ∧ x.2.2.2 < (x.2.1 + 1) * a then
      G1 a r cK ε x.2.1 x.2.2.1 x.2.2.2 else 0)
  else if x.1 = 1 then (if x.2.1 < r ∧ x.2.2.1 < a ∧ x.2.2.2 < (x.2.1 + 1) * a then
      G2 a r cK ε x.2.1 x.2.2.1 x.2.2.2 else 0)
  else (if x.2.2.1 < D ∧ x.2.2.2 < a then G3 a cK x.2.2.1 x.2.2.2 else 0)

lemma GG_range (a r cK D : ℕ) (ε : ℝ) (hε : ε ≠ 0) (x : ℕ × ℕ × ℕ × ℕ) :
    GG a r cK D ε x ∈ LinearMap.range (dF a r cK D ε) := by
  obtain ⟨h1, h2, h3⟩ := range_dF a r cK D ε hε
  unfold GG
  split_ifs with ha hb hc hd he
  · exact h1 _ hb.1 _ hb.2.1 _ hb.2.2
  · exact Submodule.zero_mem _
  · exact h2 _ hd.1 _ hd.2.1 _ hd.2.2
  · exact Submodule.zero_mem _
  · exact h3 _ he.1 _ he.2
  · exact Submodule.zero_mem _

lemma span_zero (a r D : ℕ) :
    degreeLT ℝ (a * ((r * (r + 1) + 1) * a + D)) ≤
      Submodule.span ℝ (Set.range (GG a r (r * (r + 1) + 1) D 0)) := by
  obtain ⟨cK, hcK⟩ : ∃ c, c = r * (r + 1) + 1 := ⟨_, rfl⟩
  rw [← hcK]
  set T := Submodule.span ℝ (Set.range (GG a r cK D 0)) with hT
  have m1 : ∀ s ≤ r, ∀ i < a, ∀ k < (s + 1) * a,
      ((X : ℝ[X]) ^ (a * cK * i) * Mon a r s i) * X ^ k ∈ T := by
    intro s hs i hi k hk
    have : GG a r cK D 0 (0, s, i, k) = ((X : ℝ[X]) ^ (a * cK * i) * Mon a r s i) * X ^ k := by
      simp only [GG, ite_true, hs, hi, hk, and_self, G1, B_eps_zero a s k hk]
      rw [pow_mul, pow_mul, mul_assoc]
    rw [← this]
    exact Submodule.subset_span ⟨_, rfl⟩
  have m2 : ∀ s < r, ∀ i < a, ∀ k < (s + 1) * a,
      ((X : ℝ[X]) ^ (a * cK * i) * Mon a r (s + 1) i) * X ^ ((s + 1) * a + k) ∈ T := by
    intro s hs i hi k hk
    have : GG a r cK D 0 (1, s, i, k) =
        ((X : ℝ[X]) ^ (a * cK * i) * Mon a r (s + 1) i) * X ^ ((s + 1) * a + k) := by
      simp only [GG, one_ne_zero, ite_false, ite_true, hs, hi, hk, and_self, G2, L0,
        B_eps_zero a s k hk, zero_smul, add_zero]
      have e : (X : ℝ[X]) ^ ((s + 1) * a + k) = (X ^ a) ^ (s + 1) * X ^ k := by
        rw [← pow_mul, ← pow_add, mul_comm a]
      rw [e, pow_mul, pow_mul, mul_assoc]
    rw [← this]
    exact Submodule.subset_span ⟨_, rfl⟩
  have m3 : ∀ j < D, ∀ k < a, (X : ℝ[X]) ^ (a * cK * a + a * j) * X ^ k ∈ T := by
    intro j hj k hk
    have : GG a r cK D 0 (2, 0, j, k) = (X : ℝ[X]) ^ (a * cK * a + a * j) * X ^ k := by
      simp only [GG, hj, hk, and_self, G3, ite_true]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), pow_add, pow_mul, pow_mul,
        pow_mul X a j, mul_assoc]
    rw [← this]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hmon : ∀ s, ∀ i < a, ((X : ℝ[X]) ^ (a * cK * i) * Mon a r s i).Monic ∧
      ((X : ℝ[X]) ^ (a * cK * i) * Mon a r s i).natDegree = a * cK * i + om a r s := by
    intro s i hi
    obtain ⟨h1, h2⟩ := Mon_monic a r s i hi
    refine ⟨(monic_X_pow _).mul h1, ?_⟩
    rw [(monic_X_pow _).natDegree_mul h1, natDegree_X_pow, h2]
  have hblock : ∀ i ≤ a, degreeLT ℝ (a * cK * i) ≤ T := by
    intro i
    induction i with
    | zero =>
      intro _ p hp
      have : p = 0 := by simpa [mem_degreeLT] using hp
      rw [this]; exact T.zero_mem
    | succ i ih =>
      intro hi
      have hstep : ∀ n ≤ r, degreeLT ℝ (a * cK * i + om a r (r - n)) ≤ T := by
        intro n
        induction n with
        | zero => intro _; simpa [om] using ih (by omega)
        | succ n ihn =>
          intro hn
          obtain ⟨s, hs⟩ : ∃ s, r - (n + 1) = s := ⟨_, rfl⟩
          have hs1 : r - n = s + 1 := by omega
          have hsr : s < r := by omega
          have h0 := ihn (by omega)
          rw [hs1] at h0
          rw [hs, om, Finset.sum_eq_sum_Ico_succ_bot hsr]
          have hm := hmon (s + 1) i (by omega)
          have := shift hm.1 hm.2 h0 (n := 2 * (s + 1) * a) (by
            intro k hk
            by_cases hk' : k < (s + 1) * a
            · exact m1 (s + 1) hsr i (by omega) k (hk'.trans_le (Nat.mul_le_mul_right a (by omega)))
            · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk')
              have e : 2 * (s + 1) * a = (s + 1) * a + (s + 1) * a := by ring
              exact m2 s hsr i (by omega) k' (by omega))
          rw [om] at this
          convert this using 2
          ring
      have h0 := hstep r le_rfl
      rw [Nat.sub_self] at h0
      have hm := hmon 0 i (by omega)
      have := shift hm.1 hm.2 h0 (n := a) (fun k hk => m1 0 (by omega) i (by omega) k (by omega))
      rw [add_assoc, om_zero] at this
      convert this using 2
      rw [hcK]; ring
  have htop : ∀ j ≤ D, degreeLT ℝ (a * cK * a + a * j) ≤ T := by
    intro j
    induction j with
    | zero => intro _; simpa using hblock a le_rfl
    | succ j ih =>
      intro hj
      have := shift (monic_X_pow (R := ℝ) (a * cK * a + a * j)) (natDegree_X_pow _)
        (ih (by omega)) (n := a) (m3 j (by omega))
      rwa [add_assoc, ← Nat.mul_succ] at this
  have := htop D le_rfl
  convert this using 2
  ring

/-- coefficientwise continuity in the scale `ε` -/
def CC (Φ : ℝ → ℝ[X]) : Prop := ∀ n, Continuous fun ε => (Φ ε).coeff n

lemma CC.const (p : ℝ[X]) : CC (fun _ => p) := fun _ => continuous_const
lemma CC.add {Φ Ψ : ℝ → ℝ[X]} (h : CC Φ) (h' : CC Ψ) : CC (fun ε => Φ ε + Ψ ε) := fun n => by
  simp only [coeff_add]; exact (h n).add (h' n)
lemma CC.sub {Φ Ψ : ℝ → ℝ[X]} (h : CC Φ) (h' : CC Ψ) : CC (fun ε => Φ ε - Ψ ε) := fun n => by
  simp only [coeff_sub]; exact (h n).sub (h' n)
lemma CC.mul {Φ Ψ : ℝ → ℝ[X]} (h : CC Φ) (h' : CC Ψ) : CC (fun ε => Φ ε * Ψ ε) := fun n => by
  simp only [coeff_mul]; exact continuous_finsetSum _ fun x _ => (h x.1).mul (h' x.2)
lemma CC.smul {Φ : ℝ → ℝ[X]} (h : CC Φ) : CC (fun ε => ε • Φ ε) := fun n => by
  simp only [smul_eq_C_mul, coeff_C_mul]; exact continuous_id.mul (h n)

lemma CC_B (a s : ℕ) : ∀ k, CC (fun ε => B a ε 0 s k) := by
  induction s with
  | zero => exact fun k => CC.const _
  | succ s ih =>
    intro k
    simp only [B, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    by_cases h : k < (s + 1) * a
    · simp only [h, ite_true]; exact ih k
    · simp only [h, ite_false]
      exact (((CC.const _).add (ih _).smul).mul (CC.const _)).sub (CC.const _)

lemma CC_GG (a r cK D : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : CC (fun ε => GG a r cK D ε x) := by
  unfold GG
  split_ifs
  · exact (CC.const _).mul ((CC.const _).mul (CC_B _ _ _))
  · exact CC.const _
  · exact (CC.const _).mul ((CC.const _).mul (((CC.const _).add (CC_B _ _ _).smul).mul (CC_B _ _ _)))
  · exact CC.const _
  · exact CC.const _
  · exact CC.const _

/-- A family with continuous coefficients that spans at `ε = 0` spans (modulo high degrees) for
some `ε ≠ 0`. -/
lemma span_open {ι : Type} (g : ℝ → ι → ℝ[X]) (n : ℕ) (hc : ∀ x, CC (fun ε => g ε x))
    (h0 : degreeLT ℝ n ≤ Submodule.span ℝ (Set.range (g 0))) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ v : Fin n → ℝ, ∃ p ∈ Submodule.span ℝ (Set.range (g ε)),
      ∀ i : Fin n, p.coeff i = v i := by
  have hS : ∀ e : Fin n, ∃ c : ι →₀ ℝ, c.sum (fun x r => r • g 0 x) = X ^ (e : ℕ) := fun e =>
    Finsupp.mem_span_range_iff_exists_finsupp.1 (h0 (mem_degreeLT.2 (by
      rw [degree_X_pow]; exact_mod_cast e.2)))
  choose S hS using hS
  let P : ℝ → Fin n → ℝ[X] := fun ε e => (S e).sum (fun x r => r • g ε x)
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε e i => (P ε e).coeff i
  have hMc : Continuous M := by
    refine continuous_pi fun e => continuous_pi fun i => ?_
    simp only [M, P, Finsupp.sum, finsetSum_coeff, smul_eq_C_mul, coeff_C_mul]
    exact continuous_finsetSum _ fun x _ => continuous_const.mul (hc x i)
  have hM0 : M 0 = 1 := by
    ext e i
    simp only [M, P, hS, coeff_X_pow, Matrix.one_apply, Fin.ext_iff, eq_comm]
  have hdet : ∀ᶠ ε in 𝓝 (0 : ℝ), (M ε).det ≠ 0 :=
    (hMc.matrix_det).continuousAt.eventually_ne (by rw [hM0, Matrix.det_one]; exact one_ne_zero)
  obtain ⟨ε, hdetε, hε⟩ := ((hdet.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {x : ℝ | x ≠ 0} ∈ 𝓝[≠] (0 : ℝ))).exists
  refine ⟨ε, hε, fun v => ?_⟩
  let c := Matrix.vecMul v (M ε)⁻¹
  refine ⟨∑ e, c e • P ε e, Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)),
    fun i => ?_⟩
  have h1 : Matrix.vecMul c (M ε) = v := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetε),
      Matrix.vecMul_one]
  rw [finsetSum_coeff]
  simp only [smul_eq_C_mul, coeff_C_mul]
  exact congrFun h1 i

/-! ### From a neighbourhood of `X^n` to every real polynomial of degree `n` -/

lemma chain_scale {k : ℕ} {V : Submodule ℝ ℝ[X]} (h : Chain k V) (c : ℝ) :
    ∃ W, Chain k W ∧ ∀ p ∈ V, p.comp (C c * X) ∈ W := by
  induction h with
  | base =>
    refine ⟨_, Chain.base, fun p hp => ?_⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hp
    refine Submodule.mem_span_pair.2 ⟨a, b * c, ?_⟩
    simp only [smul_eq_C_mul, mul_one, add_comp, C_comp, mul_comp, X_comp, C_mul, mul_assoc]
  | @mul k V L R _ hL hR ih =>
    obtain ⟨W, hW, hm⟩ := ih
    refine ⟨_, Chain.mul hW (hm L hL) (hm R hR), fun p hp => ?_⟩
    obtain ⟨q, hq, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 ht
    rw [add_comp, smul_comp, mul_comp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hm q hq))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))

lemma computable_scale {m : ℕ} {p : ℝ[X]} (h : p ∈ Computable m) (b c : ℝ) :
    b • p.comp (C c * X) ∈ Computable m := by
  obtain ⟨k, hk, V, hV, hp⟩ := h
  obtain ⟨W, hW, hm⟩ := chain_scale hV c
  exact ⟨k, hk, W, hW, W.smul_mem _ (hm p hp)⟩

lemma computable_of_nhds {m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ q ∈ degreeLT ℝ n, (∀ i < n, |q.coeff i| < δ) → (X ^ n + q : ℝ[X]) ∈ Computable m)
    {p : ℝ[X]} (hp : p.degree = (n : WithBot ℕ)) : p ∈ Computable m := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hnat : p.natDegree = n := natDegree_eq_of_degree_eq_some hp
  set l := p.coeff n with hl
  have hl0 : l ≠ 0 := by rw [hl, ← hnat]; exact leadingCoeff_ne_zero.2 hp0
  set S := ∑ i ∈ Finset.range n, |l⁻¹ * p.coeff i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set s : ℝ := 1 + S / δ with hs
  have hs1 : 1 ≤ s := by rw [hs]; have := div_nonneg hS0 hδ.le; linarith
  have hs0 : 0 < s := by linarith
  let P : ℝ[X] := (l⁻¹ * (s ^ n)⁻¹) • p.comp (C s * X)
  have hc : ∀ i, P.coeff i = l⁻¹ * (s ^ n)⁻¹ * (p.coeff i * s ^ i) := by
    intro i
    simp only [P, smul_eq_C_mul, coeff_C_mul, comp_C_mul_X_coeff]
  have hPn : P.coeff n = 1 := by
    rw [hc, ← hl]; field_simp
  have hmem : P - X ^ n ∈ degreeLT ℝ n := by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub, coeff_X_pow]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [hPn]; simp
    · rw [hc, coeff_eq_zero_of_natDegree_lt (by rw [hnat]; exact hlt), ite_eq_right (by omega)]
      simp
  have hsmall : ∀ i < n, |(P - X ^ n).coeff i| < δ := by
    intro i hi
    rw [coeff_sub, coeff_X_pow, ite_eq_right (by omega), sub_zero, hc]
    have hle : |l⁻¹ * p.coeff i| ≤ S :=
      Finset.single_le_sum (f := fun i => |l⁻¹ * p.coeff i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hi)
    have hpow : s ^ i * s ≤ s ^ n := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hs1 hi
    have hsn : 0 < s ^ n := pow_pos hs0 n
    have e : l⁻¹ * (s ^ n)⁻¹ * (p.coeff i * s ^ i) = (l⁻¹ * p.coeff i) * (s ^ i * (s ^ n)⁻¹) := by
      ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ i * (s ^ n)⁻¹)]
    have h2 : s ^ i * (s ^ n)⁻¹ ≤ s⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hsn, inv_mul_eq_div, le_div_iff₀ hs0]
      exact hpow
    have h3 : |l⁻¹ * p.coeff i| * (s ^ i * (s ^ n)⁻¹) ≤ S * s⁻¹ :=
      mul_le_mul hle h2 (by positivity) hS0
    have h4 : S * s⁻¹ < δ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hs0, hs]
      have : δ * (1 + S / δ) = δ + S := by field_simp
      linarith
    linarith
  have h1 := h _ hmem hsmall
  rw [add_sub_cancel] at h1
  have h2 := computable_scale h1 (l * s ^ n) s⁻¹
  have : (l * s ^ n) • P.comp (C s⁻¹ * X) = p := by
    ext i
    rw [smul_eq_C_mul, coeff_C_mul, comp_C_mul_X_coeff, hc]
    have : s⁻¹ ^ i * s ^ i = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs0.ne', one_pow]
    have hsn : s ^ n ≠ 0 := (pow_pos hs0 n).ne'
    calc l * s ^ n * (l⁻¹ * (s ^ n)⁻¹ * (p.coeff i * s ^ i) * s⁻¹ ^ i)
        = (l * l⁻¹) * (s ^ n * (s ^ n)⁻¹) * p.coeff i * (s⁻¹ ^ i * s ^ i) := by ring
      _ = p.coeff i := by rw [mul_inv_cancel₀ hl0, mul_inv_cancel₀ hsn, this]; ring
  rwa [this] at h2

lemma covers_of_computable {m n : ℕ} (h : ∀ p : ℝ[X], p.degree = (n : WithBot ℕ) → p ∈ Computable m) :
    Covers m n := by
  rintro _ ⟨p, hp, rfl⟩
  exact subset_closure ⟨p, ⟨h p hp, hp⟩, rfl⟩

/-! ### The main construction -/

/-- number of products of the program with `a = q²` -/
def cost (r q : ℕ) : ℕ :=
  (r + 2) * (q * q) + (r + 2) * (3 * q + 3) + 2 * (3 * r * (r + 1) + 3 * r + 1 + r) + Ds r

/-- Every real polynomial of degree `q²((r²+r+1)q² + Ds r)` is computable with `cost r q`
nonscalar products. -/
theorem computable_main (r q : ℕ) (hq : 0 < q) (p : ℝ[X])
    (hp : p.degree = ((q * q * ((r * (r + 1) + 1) * (q * q) + Ds r) : ℕ) : WithBot ℕ)) :
    p ∈ Computable (cost r q) := by
  set a := q * q with ha
  have ha0 : 0 < a := Nat.mul_pos hq hq
  set cK := r * (r + 1) + 1 with hcK
  set n := a * (cK * a + Ds r) with hn
  obtain ⟨ε, hε, hspan⟩ := span_open (GG a r cK (Ds r)) n (CC_GG a r cK (Ds r))
    (span_zero a r (Ds r))
  have hdir : ∀ e : Fin n, ∃ η : Par, ∀ i : Fin n,
      (dF a r cK (Ds r) ε η).coeff i = if i = e then 1 else 0 := by
    intro e
    obtain ⟨P, hP, hPc⟩ := hspan (fun i => if i = e then 1 else 0)
    have hle : Submodule.span ℝ (Set.range (GG a r cK (Ds r) ε)) ≤
        LinearMap.range (dF a r cK (Ds r) ε) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact GG_range a r cK (Ds r) ε hε x
    obtain ⟨η, rfl⟩ := hle hP
    exact ⟨η, hPc⟩
  choose η hη using hdir
  let ℓ : (Fin n → ℝ) →ₗ[ℝ] Par := Fintype.linearCombination ℝ η
  have hD := HD_F a r cK (Ds r) ε ℓ
  obtain ⟨δ, hδ, hloc⟩ := local_surj hD n (by rw [map_zero, F_zero])
    (fun e => F_mem a r cK (by omega) ε (ℓ e)) (by
      intro v
      refine ⟨v, fun i => ?_⟩
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, finsetSum_coeff]
      simp only [map_smul, smul_eq_C_mul, coeff_C_mul, hη]
      simp)
  refine computable_of_nhds hδ (n := n) (fun Q hQ hQδ => ?_) hp
  obtain ⟨e, he⟩ := hloc Q hQ hQδ
  rw [← he]
  have := F_computable q hq ε (ℓ e) r cK (Ds r) (3 * r * (r + 1) + 3 * r + 1 + r) (by omega)
    (by omega) (by rw [hcK]; nlinarith) (by omega)
  exact this

theorem covers_main (r q : ℕ) (hq : 0 < q) :
    Covers (cost r q) (q * q * ((r * (r + 1) + 1) * (q * q) + Ds r)) :=
  covers_of_computable (computable_main r q hq)

lemma computable_mono {m n : ℕ} (h : m ≤ n) : Computable m ⊆ Computable n :=
  fun _ ⟨k, hk, V, hV, hp⟩ => ⟨k, hk.trans h, V, hV, hp⟩

lemma covers_mono {m n r : ℕ} (h : m ≤ n) (hc : Covers m r) : Covers n r :=
  hc.trans (closure_mono (Set.image_mono (Set.inter_subset_inter_left _ (computable_mono h))))

/-! ### The value `d m` and its asymptotics -/

lemma covers_zero (m : ℕ) : Covers m 0 := by
  refine covers_of_computable fun p hp => ⟨0, Nat.zero_le _, _, Chain.base, ?_⟩
  rw [eq_C_of_degree_le_zero hp.le, ← mul_one (C (p.coeff 0)), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma bddAbove_covers (m : ℕ) : BddAbove {r | Covers m r} :=
  ⟨m ^ 2 + 4 * m + 2, fun r hr => by have := covers_bound hr; omega⟩

/-- The supremum defining `d m` is attained: `d m` is the maximum in the problem statement. -/
theorem d_isGreatest (m : ℕ) : IsGreatest {r | Covers m r} (d m) :=
  ⟨Nat.sSup_mem ⟨0, covers_zero m⟩ (bddAbove_covers m), fun _ hr => le_csSup (bddAbove_covers m) hr⟩

theorem d_upper (m : ℕ) : d m + 1 ≤ m ^ 2 + 4 * m + 2 := covers_bound (d_isGreatest m).1

theorem d_lower (r q m : ℕ) (hq : 0 < q) (hm : cost r q ≤ m) :
    (r * (r + 1) + 1) * q ^ 4 ≤ d m := by
  have h := (d_isGreatest m).2 (covers_mono hm (covers_main r q hq))
  refine le_trans ?_ h
  have : q * q * ((r * (r + 1) + 1) * (q * q) + Ds r) =
      (r * (r + 1) + 1) * q ^ 4 + q * q * Ds r := by ring
  omega

/-! ### All smaller degrees at once -/

lemma chain_X {k : ℕ} {V : Submodule ℝ ℝ[X]} (h : Chain k V) : (X : ℝ[X]) ∈ V := by
  induction h with
  | base => exact Submodule.subset_span (by simp)
  | mul _ _ _ ih => exact Submodule.mem_sup_left ih

/-- The single monomial of the target degree costs only `O_r(q)` products. -/
lemma ext_monomial (q cK D : ℕ) {V : Submodule ℝ ℝ[X]} (h1 : (1 : ℝ[X]) ∈ V) (hX : X ∈ V) :
    ∃ W, Ext (q + (q + (cK + (q + (q + (D + 1)))))) V W ∧
      (X : ℝ[X]) ^ (q * q * (cK * (q * q) + D)) ∈ W := by
  obtain ⟨W1, e1, m1⟩ := ext_pow q h1 hX
  obtain ⟨W2, e2, m2⟩ := ext_pow q (e1.le h1) (m1 q le_rfl)
  have t2 := e1.trans e2
  obtain ⟨W3, e3, m3⟩ := ext_pow cK (t2.le h1) (m2 q le_rfl)
  have t3 := t2.trans e3
  obtain ⟨W4, e4, m4⟩ := ext_pow q (t3.le h1) (m3 cK le_rfl)
  have t4 := t3.trans e4
  obtain ⟨W5, e5, m5⟩ := ext_pow q (t4.le h1) (m4 q le_rfl)
  have t5 := t4.trans e5
  obtain ⟨W6, e6, m6⟩ := ext_pow D (t5.le h1) (e5.le (e4.le (e3.le (m2 q le_rfl))))
  obtain ⟨W7, e7, m7⟩ := ext_mul (e6.le (m5 q le_rfl)) (m6 D le_rfl)
  refine ⟨W7, ?_, ?_⟩
  · have := (t5.trans e6).trans e7
    convert this using 1
    ring
  · convert m7 using 1
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring

/-- number of products that suffices for *all* degrees below `q²((r²+r+1)q² + Ds r)` -/
def cost' (r q : ℕ) : ℕ :=
  cost r q + (q + (q + ((r * (r + 1) + 1) + (q + (q + (Ds r + 1))))))

/-- Every real polynomial of degree less than `q²((r²+r+1)q² + Ds r)` is computable, exactly, with
`cost' r q` nonscalar products. -/
theorem computable_lt (r q : ℕ) (hq : 0 < q) (p : ℝ[X])
    (hp : p.natDegree < q * q * ((r * (r + 1) + 1) * (q * q) + Ds r)) :
    p ∈ Computable (cost' r q) := by
  set n := q * q * ((r * (r + 1) + 1) * (q * q) + Ds r) with hn
  have hlt : p.degree < (X ^ n : ℝ[X]).degree := by
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  have hdeg : (p + X ^ n).degree = (n : WithBot ℕ) := by
    rw [degree_add_eq_right_of_degree_lt hlt, degree_X_pow]
  obtain ⟨k, hk, V, hV, hpV⟩ := computable_main r q hq (p + X ^ n) hdeg
  obtain ⟨W, eW, mW⟩ := ext_monomial q (r * (r + 1) + 1) (Ds r) (chain_mono hV) (chain_X hV)
  refine ⟨_, Nat.add_le_add_right hk _, W, eW.chain hV, ?_⟩
  have := W.sub_mem (eW.le hpV) mW
  rwa [← hn, add_sub_cancel_right] at this

/-- For each `r`, an explicit quadratic bound valid for all budgets. -/
theorem computable_lt_real (r : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, c ≤ √((m : ℝ) / (r + 2)) →
    ∀ p : ℝ[X], (p.natDegree : ℝ) <
      ((r * (r + 1) + 1 : ℕ) : ℝ) * (√((m : ℝ) / (r + 2)) - c) ^ 4 → p ∈ Computable m := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ, c₁ = 3 * (r + 2) + 2 * (3 * r * (r + 1) + 3 * r + 1 + r) + Ds r +
    (r * (r + 1) + 1) + Ds r + 1 := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = 3 * (r + 2) + 4 + c₁ := ⟨_, rfl⟩
  refine ⟨c₀ + 2, by positivity, fun m hm p hp => ?_⟩
  set x := √((m : ℝ) / (r + 2)) with hx
  have hxsq : x ^ 2 = m / (r + 2) := Real.sq_sqrt (by positivity)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌊x - (c₀ + 1)⌋₊ := ⟨_, rfl⟩
  have hx1 : 1 ≤ x - (c₀ + 1) := by linarith
  have hq1 : 0 < q := by rw [hq]; exact Nat.floor_pos.2 hx1
  have hqle : (q : ℝ) ≤ x - (c₀ + 1) := by rw [hq]; exact Nat.floor_le (by linarith)
  have hqgt : x - (c₀ + 2) < q := by
    have := Nat.lt_floor_add_one (x - (c₀ + 1))
    rw [← hq] at this
    linarith
  have hcost : cost' r q ≤ m := by
    have h1 : cost' r q ≤ (r + 2) * (q * q + c₀ * q) := by
      have h3 : c₁ ≤ c₁ * q := Nat.le_mul_of_pos_right _ hq1
      have h4 : c₀ * q ≤ (r + 2) * (c₀ * q) := Nat.le_mul_of_pos_left _ (by omega)
      have h5 : cost' r q = (r + 2) * (q * q) + ((3 * (r + 2) + 4) * q + c₁) := by
        unfold cost' cost; rw [hc₁]; ring
      have h6 : (3 * (r + 2) + 4) * q + c₁ ≤ c₀ * q := by
        rw [hc₀, add_mul (3 * (r + 2) + 4) c₁ q]
        exact Nat.add_le_add_left h3 _
      calc cost' r q = _ := h5
        _ ≤ (r + 2) * (q * q) + c₀ * q := Nat.add_le_add_left h6 _
        _ ≤ (r + 2) * (q * q) + (r + 2) * (c₀ * q) := Nat.add_le_add_left h4 _
        _ = (r + 2) * (q * q + c₀ * q) := (mul_add _ _ _).symm
    have h2 : (((r + 2) * (q * q + c₀ * q) : ℕ) : ℝ) ≤ m := by
      push_cast
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hc0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
      have h3 : (q : ℝ) * q + c₀ * q ≤ x ^ 2 := by nlinarith
      have hr2 : (0 : ℝ) < r + 2 := by positivity
      calc ((r : ℝ) + 2) * (q * q + c₀ * q) ≤ (r + 2) * x ^ 2 :=
            mul_le_mul_of_nonneg_left h3 hr2.le
        _ = m := by rw [hxsq]; field_simp
    exact h1.trans (by exact_mod_cast h2)
  refine computable_mono hcost (computable_lt r q hq1 p ?_)
  have hle : ((r * (r + 1) + 1 : ℕ) : ℝ) * (x - (c₀ + 2)) ^ 4 ≤
      ((r * (r + 1) + 1 : ℕ) : ℝ) * (q : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hqgt.le 4) (Nat.cast_nonneg _)
  have h7 : (p.natDegree : ℝ) < (((r * (r + 1) + 1) * q ^ 4 : ℕ) : ℝ) := by
    push_cast at hle hp ⊢
    linarith
  have h8 : p.natDegree < (r * (r + 1) + 1) * q ^ 4 := by exact_mod_cast h7
  have : q * q * ((r * (r + 1) + 1) * (q * q) + Ds r) =
      (r * (r + 1) + 1) * q ^ 4 + q * q * Ds r := by ring
  omega

/-- **Uniform exact evaluation.** For every `b < 1` and every sufficiently large budget `m`, every
real polynomial of degree at most `b m²` is computed exactly by a real straight-line program with
at most `m` nonscalar multiplications. -/
theorem computable_all_degrees (b : ℝ) (hb : b < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ p : ℝ[X], (p.natDegree : ℝ) ≤ b * (m : ℝ) ^ 2 → p ∈ Computable m := by
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  -- choose `r` with `(r²+r+1)/(r+2)² > b`
  obtain ⟨r, hr⟩ : ∃ r : ℕ, b < ((r * (r + 1) + 1 : ℕ) : ℝ) / ((r : ℝ) + 2) ^ 2 := by
    have hlim : Tendsto (fun r : ℕ => 1 - 3 * ((r : ℝ))⁻¹) atTop (𝓝 (1 - 3 * 0)) :=
      tendsto_const_nhds.sub (hinv.const_mul 3)
    have hev : ∀ᶠ r : ℕ in atTop, b < 1 - 3 * ((r : ℝ))⁻¹ :=
      hlim.eventually_const_lt (by linarith)
    obtain ⟨r, hr, hr1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    refine ⟨r, hr.trans_le ?_⟩
    have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have : 1 - 3 * (r : ℝ)⁻¹ = (r - 3) / r := by field_simp
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨c, hc, hlow⟩ := computable_lt_real r
  have hr2 : (0 : ℝ) < r + 2 := by positivity
  have hsq : Tendsto (fun m : ℕ => √((m : ℝ) / (r + 2))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hr2)
  have hratio : Tendsto (fun m : ℕ => 1 - c * (√((m : ℝ) / (r + 2)))⁻¹) atTop (𝓝 (1 - c * 0)) :=
    tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp hsq).const_mul c)
  have hmain : Tendsto (fun m : ℕ => ((r * (r + 1) + 1 : ℕ) : ℝ) / ((r : ℝ) + 2) ^ 2 *
      (1 - c * (√((m : ℝ) / (r + 2)))⁻¹) ^ 4) atTop
      (𝓝 (((r * (r + 1) + 1 : ℕ) : ℝ) / ((r : ℝ) + 2) ^ 2 * (1 - c * 0) ^ 4)) :=
    (hratio.pow 4).const_mul _
  have hev := hmain.eventually_const_lt (u := b) (by simpa using hr)
  filter_upwards [hev, hsq.eventually_ge_atTop c, hsq.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with m h1 h2 h3 h4 p hp
  have hm : (0 : ℝ) < m := by exact_mod_cast h4
  refine hlow m h2 p (hp.trans_lt ?_)
  have hstep : b * (m : ℝ) ^ 2 < ((r * (r + 1) + 1 : ℕ) : ℝ) / ((r : ℝ) + 2) ^ 2 *
      (1 - c * (√((m : ℝ) / (r + 2)))⁻¹) ^ 4 * (m : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right h1 (by positivity)
  refine hstep.trans_eq ?_
  set x := √((m : ℝ) / (r + 2)) with hx
  have hxsq : x ^ 2 = m / (r + 2) := Real.sq_sqrt (by positivity)
  have hm' : (m : ℝ) = x ^ 2 * (r + 2) := by rw [hxsq]; field_simp
  rw [hm']
  field_simp

/-- Every degree `r ≤ b m²`, `b < 1`, satisfies the covering property of MF-25 once `m` is large. -/
theorem covers_all_degrees (b : ℝ) (hb : b < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (r : ℝ) ≤ b * (m : ℝ) ^ 2 → Covers m r := by
  filter_upwards [computable_all_degrees b hb] with m hm r hr
  exact covers_of_computable fun p hp =>
    hm p (by rw [natDegree_eq_of_degree_eq_some hp]; exact hr)

/-- **Conjecture 2 of MF-25.** -/
theorem tendsto_d_div_sq : Tendsto (fun m : ℕ => (d m : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨b', hb', hb1⟩ := exists_between (max_lt hb one_pos)
    have hbb : b < b' := (le_max_left _ _).trans_lt hb'
    have hb0 : 0 < b' := (le_max_right _ _).trans_lt hb'
    have hsmall : Tendsto (fun m : ℕ => b' - ((m : ℝ))⁻¹ * ((m : ℝ))⁻¹) atTop (𝓝 (b' - 0 * 0)) :=
      tendsto_const_nhds.sub (hinv.mul hinv)
    filter_upwards [covers_all_degrees b' hb1, eventually_gt_atTop 0,
      hsmall.eventually_const_lt (u := b) (by linarith)] with m hm h4 h5
    have hm0 : (0 : ℝ) < m := by exact_mod_cast h4
    have hpos : 0 ≤ b' * (m : ℝ) ^ 2 := by positivity
    have h6 := (d_isGreatest m).2 (hm ⌊b' * (m : ℝ) ^ 2⌋₊ (Nat.floor_le hpos))
    have h7 : (⌊b' * (m : ℝ) ^ 2⌋₊ : ℝ) ≤ d m := by exact_mod_cast h6
    have h8 := Nat.lt_floor_add_one (b' * (m : ℝ) ^ 2)
    rw [lt_div_iff₀ (by positivity)]
    have h9 : b * (m : ℝ) ^ 2 < (b' - ((m : ℝ))⁻¹ * ((m : ℝ))⁻¹) * (m : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right h5 (by positivity)
    have h10 : (b' - ((m : ℝ))⁻¹ * ((m : ℝ))⁻¹) * (m : ℝ) ^ 2 = b' * (m : ℝ) ^ 2 - 1 := by
      field_simp
    linarith
  · intro b hb
    have hlim : Tendsto (fun m : ℕ => 1 + 4 * ((m : ℝ))⁻¹ + 2 * (((m : ℝ))⁻¹ * ((m : ℝ))⁻¹)) atTop
        (𝓝 (1 + 4 * 0 + 2 * (0 * 0))) :=
      (tendsto_const_nhds.add (hinv.const_mul 4)).add ((hinv.mul hinv).const_mul 2)
    have hev := hlim.eventually_lt_const (u := b) (by linarith)
    filter_upwards [hev, eventually_gt_atTop 0] with m h1 h4
    refine lt_of_le_of_lt ?_ h1
    have hm : (0 : ℝ) < m := by exact_mod_cast h4
    rw [div_le_iff₀ (by positivity)]
    have hu : (d m : ℝ) + 1 ≤ (m : ℝ) ^ 2 + 4 * m + 2 := by exact_mod_cast d_upper m
    have : (1 + 4 * ((m : ℝ))⁻¹ + 2 * (((m : ℝ))⁻¹ * ((m : ℝ))⁻¹)) * (m : ℝ) ^ 2 =
        (m : ℝ) ^ 2 + 4 * m + 2 := by field_simp
    rw [this]
    linarith

/-- **Sharp form of the Paterson--Stockmeyer exponent constant over `ℝ`.** For every `δ > 0` and all
large `n`, every real polynomial of degree at most `n` is evaluated exactly with at most
`(1 + δ) √n` nonscalar multiplications. -/
theorem sqrt_upper (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) ≤ (1 + δ) * √(n : ℝ) ∧
      ∀ p : ℝ[X], p.natDegree ≤ n → p ∈ Computable m := by
  have hb : ((1 + δ / 2) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (computable_all_degrees _ hb)
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsq.eventually_ge_atTop (M + 2 / δ + 1)] with n hn
  have hδ2 : 0 < 2 / δ := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  refine ⟨⌈(1 + δ / 2) * √(n : ℝ)⌉₊, ?_, fun p hp => hM _ ?_ p ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (a := (1 + δ / 2) * √(n : ℝ)) (by positivity)).le
    have h2 : 1 ≤ δ / 2 * √(n : ℝ) := by
      have : δ / 2 * (2 / δ) ≤ δ / 2 * √(n : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : δ / 2 * (2 / δ) = 1 := by field_simp
      linarith
    linarith
  · have h1 := Nat.le_ceil ((1 + δ / 2) * √(n : ℝ))
    have h2 : 0 ≤ δ / 2 * √(n : ℝ) := by positivity
    have : (M : ℝ) ≤ ⌈(1 + δ / 2) * √(n : ℝ)⌉₊ := by linarith
    exact_mod_cast this
  · have h1 := Nat.le_ceil ((1 + δ / 2) * √(n : ℝ))
    have h2 : ((1 + δ / 2) * √(n : ℝ)) ^ 2 ≤ (⌈(1 + δ / 2) * √(n : ℝ)⌉₊ : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h2
    have h3 : (p.natDegree : ℝ) ≤ n := by exact_mod_cast hp
    have hpos : 0 < (1 + δ / 2) ^ 2 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    calc (p.natDegree : ℝ) * (1 + δ / 2) ^ 2 ≤ n * (1 + δ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 hpos.le
      _ ≤ _ := by rw [mul_comm]; exact h2

/-- The matching lower bound: if all real polynomials of degree exactly `n` are computable (or just
approximable in degree `n`) with `m` products, then `n ≤ (m + 2)²`. -/
theorem sqrt_lower (m n : ℕ) (h : Covers m n) : √(n : ℝ) ≤ m + 2 := by
  have h1 := covers_bound h
  have h2 : (n : ℝ) + 1 ≤ (m : ℝ) ^ 2 + 4 * m + 2 := by exact_mod_cast h1
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

end MF25

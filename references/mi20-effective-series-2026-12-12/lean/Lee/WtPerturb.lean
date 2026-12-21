import Lee.WtNorm
import Lee.WtMon
import Lee.WtBochner

/-! A small perturbation of a dense range gives a uniform contraction.
Approximants in the range are orthogonal to the holomorphic polynomials.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory
open scoped ContDiff ComplexConjugate

variable {μ : Measure X} [IsProbabilityMeasure μ]
  {ψ : X → ℝ} {u v : F} {s t : ℝ} {n : ℕ}

theorem Nice.add (hu : Nice n u) (hv : Nice n v) : Nice n (u+v) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

theorem Nice.sub (hu : Nice n u) (hv : Nice n v) : Nice n (u-v) :=
  ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

theorem Nice.homog {n : ℕ} (G : Coeff n) : Nice n (Wt.homog G) :=
  ⟨smooth_homog G, equiv_homog G⟩

theorem Nice.op (hu : Nice n u) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (he : Equiv 0 (cplx ψ)) (t : ℝ) : Nice n (A ψ t u) := by
  refine ⟨hu.1.A hp t, ?_⟩
  have hada (i : Bool) : Equiv n (adj ψ t i (L i u)) :=
    (equiv_B_L i hu.1 hu.2).neg.add
      ((equiv_BL i hu.1 hu.2 (Smooth.cplx hp) he).smul (t:ℂ))
  exact (hada false).add (hada true)

theorem sq_add_eq (hs : ∀ᵐ z ∂μ, z ∈ U) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (s : ℝ) (hu : Smooth u) (hv : Smooth v) :
    Sq μ ψ s (u+v) = Sq μ ψ s u + Sq μ ψ s v + 2 * prod μ ψ s u v := by
  rw [sq_eq_prod, prod_add_left hs hp s hu hv (hu.add hv),
    prod_add_right hs hp s hu hu hv, prod_add_right hs hp s hv hu hv,
    prod_self, prod_self, prod_comm μ ψ s v u]
  ring

theorem sq_sub_eq (hs : ∀ᵐ z ∂μ, z ∈ U) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (s : ℝ) (hu : Smooth u) (hv : Smooth v) :
    Sq μ ψ s (u-v) = Sq μ ψ s u + Sq μ ψ s v - 2 * prod μ ψ s u v := by
  rw [sq_eq_prod, prod_sub_left hs hp s hu hv (hu.sub hv),
    prod_sub_right hs hp s hu hu hv, prod_sub_right hs hp s hv hu hv,
    prod_self, prod_self, prod_comm μ ψ s v u]
  ring

theorem sq_add_le (hs : ∀ᵐ z ∂μ, z ∈ U) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (s : ℝ) (hu : Smooth u) (hv : Smooth v) :
    Sq μ ψ s (u+v) ≤ 2*(Sq μ ψ s u + Sq μ ψ s v) := by
  linarith only [sq_add_eq hs hp s hu hv, sq_sub_eq hs hp s hu hv,
    sq_pos μ ψ s (u-v)]

theorem sq_sub_le (hs : ∀ᵐ z ∂μ, z ∈ U) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (s : ℝ) (hu : Smooth u) (hv : Smooth v) :
    Sq μ ψ s (u-v) ≤ 2*(Sq μ ψ s u + Sq μ ψ s v) := by
  linarith only [sq_add_eq hs hp s hu hv, sq_sub_eq hs hp s hu hv,
    sq_pos μ ψ s (u+v)]

theorem prod_A_eq (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (s : ℝ) (hu : Smooth u) (hv : Smooth v) :
    prod μ ψ s u (A ψ s v) =
      prod μ ψ s (L false u) (L false v) + prod μ ψ s (L true u) (L true v) := by
  rw [A, prod_add_right hs hp s hu ((hv.L false).adj hp s false)
    ((hv.L true).adj hp s true), ← ibp hs hi hp s false hu (hv.L false),
    ← ibp hs hi hp s true hu (hv.L true)]

theorem prod_A_le (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (s : ℝ) (hu : Smooth u) (hv : Smooth v) :
    2 * prod μ ψ s u (A ψ s v) ≤ Energy μ ψ s u + Energy μ ψ s v := by
  have h (i : Bool) : 2 * prod μ ψ s (L i u) (L i v) ≤
      Sq μ ψ s (L i u) + Sq μ ψ s (L i v) := by
    have := sq_pos μ ψ s (L i u - L i v)
    rwa [sq_sub_eq hs hp s (hu.L i) (hv.L i), sub_nonneg] at this
  rw [prod_A_eq hs hi hp s hu hv, Energy, Energy]
  linarith only [h false, h true]

theorem prod_orth (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (s : ℝ) (G : Coeff n) (hv : Smooth v) :
    prod μ ψ s (homog G) (A ψ s v) = 0 := by
  have h (i : Bool) : prod μ ψ s (L i (homog G)) (L i v) = 0 := by
    rw [prod_congr hs ψ s (show Set.EqOn (L i (homog G)) 0 U from
      fun _ hz => L_homog i G hz) (Set.eqOn_refl _ _)]
    simp [prod]
  rw [prod_A_eq hs hi hp s (smooth_homog G) hv, h, h, add_zero]

theorem sq_dominates (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (s : ℝ) (G : Coeff n) (hv : Smooth v) :
    Sq μ ψ s (A ψ s v) ≤ Sq μ ψ s (A ψ s v + homog G) := by
  rw [sq_add_eq hs hp s (hv.A hp s) (smooth_homog G),
    prod_comm μ ψ s (A ψ s v), prod_orth hs hi hp s G hv]
  linarith only [sq_pos μ ψ s (homog G)]

theorem contract_step (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (hc : Curved n ψ)
    (hs' : s ∈ Set.Icc (0:ℝ) 1) (hd : DenseAt μ n ψ s)
    (hpert : ∀ v : F, Smooth v →
      Sq μ ψ s (A ψ s v - A ψ t v) ≤ (1/32:ℝ) * Energy μ ψ s v)
    (hu : Nice n u) :
    ∃ (v : F) (G : Coeff n), Nice n v ∧
      Sq μ ψ s (u - (A ψ t v + homog G)) ≤ 1/2 * Sq μ ψ s u := by
  rcases (sq_pos μ ψ s u).eq_or_lt with hz | hpos
  · refine ⟨0, 0, ⟨Smooth.zero, Equiv.zero n⟩, ?_⟩
    simp [A_zero, homog_zero, ← hz]
  obtain ⟨v,G,hv,hr⟩ := hd u hu (Sq μ ψ s u / 16) (by positivity)
  have he := bochner hs hi hp hc hs' hv.1 hv.2
  have hav := sq_dominates hs hi hp s G hv.1
  have hb := sq_sub_le hs hp s hu.1 (hu.1.sub ((hv.1.A hp s).add (smooth_homog G)))
  rw [sub_sub_cancel] at hb
  have hdiff := hpert v hv.1
  refine ⟨v,G,hv,?_⟩
  have hq := sq_add_le hs hp s (hu.1.sub ((hv.1.A hp s).add (smooth_homog G)))
    ((hv.1.A hp s).sub (hv.1.A hp t))
  rw [show (u - (A ψ s v + homog G)) + (A ψ s v - A ψ t v) =
    u - (A ψ t v + homog G) by abel] at hq
  linarith only [hpos,hr,he,hav,hb,hdiff,hq]

/-- The residual in the dense range estimate controls the distance to
a homogeneous holomorphic polynomial. This avoids any limiting projection. -/
theorem estimate_of_dense (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (hc : Curved n ψ)
    (hd : DenseAt μ n ψ 1) (hu : Nice n u) {ε : ℝ} (he : 0 < ε) :
    ∃ G : Coeff n, Sq μ ψ 1 (u - homog G) ≤ Energy μ ψ 1 u + ε := by
  obtain ⟨v,G,hv,hr⟩ := hd u hu ε he
  refine ⟨G,?_⟩
  rw [show u - (A ψ 1 v + homog G) = u - homog G - A ψ 1 v by abel,
      sq_sub_eq hs hp 1 (hu.1.sub (smooth_homog G)) (hv.1.A hp 1),
      prod_sub_left hs hp 1 hu.1 (smooth_homog G) (hv.1.A hp 1),
      prod_orth hs hi hp 1 G hv.1] at hr
  have hb := bochner hs hi hp hc (t:=1) ⟨zero_le_one,le_rfl⟩ hv.1 hv.2
  linarith only [hr, hb, prod_A_le hs hi hp 1 hu.1 hv.1, sq_pos μ ψ 1 (A ψ 1 v)]

end Lee.Phase.Wt

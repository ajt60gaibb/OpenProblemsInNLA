import Lee.WtAdjoint
import Lee.WtComm

/-!
The weighted Bochner bound on the product of two unit spheres. The diagonal
term in the commutator is at least two for every interpolation parameter.
The other contribution is the nonnegative curvature form.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open MeasureTheory Complex
open scoped ContDiff ComplexConjugate

variable {μ : Measure X} [IsProbabilityMeasure μ]
  {n : ℕ} {ψ : X → ℝ} {t : ℝ} {u : F} {z : X}

private theorem bochner_algebra (v : Bool → ℂ) (D : Bool → Bool → ℂ)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ (∑ i, ∑ j, (D i j + (if i=j then (n:ℂ) else 0)) * v i * conj (v j)).re) :
    2 * (‖v false‖^2 + ‖v true‖^2) ≤
      ∑ i, ∑ j, (((if i=j then (n:ℂ) + 2 else 0) +
        (t:ℂ) * D i j) * v i * conj (v j)).re := by
  let c : ℝ := ((1-t)*n+2)
  have he (i j : Bool) :
      (((if i=j then (n:ℂ) + 2 else 0) + (t:ℂ) * D i j) * v i * conj (v j)).re =
      t * ((D i j + (if i=j then (n:ℂ) else 0)) * v i * conj (v j)).re +
        (if i=j then c * ‖v i‖^2 else 0) := by
    rw [← Complex.re_ofReal_mul]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      rw [show (((n:ℂ) + 2 + t * D i i) * v i * conj (v i)) =
          (t:ℂ) * ((D i i + (n:ℂ)) * v i * conj (v i)) +
            (c:ℂ) * (v i * conj (v i)) by unfold c; push_cast; ring]
      simp only [Complex.mul_conj, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.sq_norm]
    · simp [h, mul_assoc]
  have hnon := mul_nonneg ht.1 hc
  simp only [Complex.re_sum] at hnon
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hc' : 2 ≤ c := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2) (Nat.cast_nonneg _))
  have hs : 2 * (‖v false‖^2 + ‖v true‖^2) ≤ c * (‖v false‖^2 + ‖v true‖^2) :=
    mul_le_mul_of_nonneg_right hc' (by positivity)
  refine hs.trans ?_
  rw [show (∑ i, ‖v i‖ ^ 2) = ‖v false‖^2 + ‖v true‖^2 by
    rw [Fintype.sum_bool, add_comm]]
  exact le_add_of_nonneg_left hnon

private def weightedComm (ψ : X → ℝ) (t : ℝ) (u : F) (i j : Bool) : F :=
  L j (adj ψ t i (L i u)) - adj ψ t i (L j (L i u))

private theorem weightedComm_eq
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (hu : Smooth u)
    (hz : z ∈ U) (i j : Bool)
    (hh : L j (B i (L i u)) z = B i (L j (L i u)) z -
      (if i=j then (n:ℂ)+2 else 0)*L i u z) :
    weightedComm ψ t u i j z =
      ((if i=j then (n:ℂ)+2 else 0) + (t : ℂ) * L j (B i (cplx ψ)) z) * L i u z := by
  have hb := (Smooth.cplx hp).B i
  have hl := hu.L i
  unfold weightedComm adj
  rw [Pi.sub_apply, L_add j (hl.B i).neg ((hb.mul hl).smul _) hz, L_neg j (hl.B i) hz,
    L_smul j _ (hb.mul hl) hz, L_mul j hb hl hz, hh]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

private theorem integrate_lower
    (hs : ∀ᵐ z ∂μ, z ∈ U) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (hc : Curved n ψ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : Smooth u)
    (hcomm : ∀ i j z, z ∈ U → L j (B i (L i u)) z = B i (L j (L i u)) z -
      (if i=j then (n:ℂ)+2 else 0)*L i u z)
    : 2 * Energy μ ψ t u ≤ ∑ i, ∑ j, prod μ ψ t (weightedComm ψ t u i j) (L j u) := by
  have h1 (i : Bool) := integrable_sq hs hp t (hu.L i)
  have hcmt (i j : Bool) : Smooth (weightedComm ψ t u i j) :=
    (((hu.L i).adj hp t i).L j).sub (((hu.L i).L j).adj hp t i)
  have h2 (i j : Bool) := integrable_prod hs hp t (hcmt i j) (hu.L j)
  let g (i j : Bool) (z : X) := Real.exp (-t * ψ z) *
      (weightedComm ψ t u i j z * conj (L j u z)).re
  have hg (i : Bool) : Integrable (fun z => ∑ j, g i j z) μ :=
    integrable_finsetSum _ (fun j _ => h2 i j)
  have he : (∑ i, ∑ j, prod μ ψ t (weightedComm ψ t u i j) (L j u)) =
      ∫ z, ∑ i, ∑ j, g i j z ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hg i)]
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_finsetSum _ (fun j _ => h2 i j)).symm
  rw [he, Energy, Sq, Sq, ← integral_add (h1 false) (h1 true), ← integral_const_mul]
  apply integral_mono_ae (((h1 false).add (h1 true)).const_mul _) (integrable_finsetSum _
    (fun i _ => hg i))
  refine hs.mono fun z hz => ?_
  have h := bochner_algebra (fun i => L i u z) (fun i j => L j (B i (cplx ψ)) z)
    ht (hc z hz _)
  have heq (i j : Bool) := weightedComm_eq (t := t) hp hu hz i j (hcomm i j z hz)
  change 2 * (Real.exp (-t * ψ z) * ‖L false u z‖ ^ 2 +
    Real.exp (-t * ψ z) * ‖L true u z‖ ^ 2) ≤ ∑ i, ∑ j, g i j z
  simp only [g, heq, ← Finset.mul_sum]
  rw [← mul_add, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

private theorem integrate_upper
    (hs : ∀ᵐ z ∂μ, z ∈ U) (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (t : ℝ) (hu : Smooth u)
    (hip : ∀ i : Bool, ∀ {f g : F}, Smooth f → Smooth g →
      prod μ ψ t (L i f) g = prod μ ψ t f (adj ψ t i g))
    (hLL : ∀ i j z, z ∈ U → L j (L i u) z = L i (L j u) z) :
    ∑ i, ∑ j, prod μ ψ t (weightedComm ψ t u i j) (L j u) ≤ Sq μ ψ t (A ψ t u) := by
  let a := fun i => adj ψ t i (L i u)
  have ha (i : Bool) : Smooth (a i) := (hu.L i).adj hp t i
  have h (i j : Bool) : prod μ ψ t (weightedComm ψ t u i j) (L j u)
      ≤ prod μ ψ t (a i) (a j) := by
    have hc : Set.EqOn (L i (L j u)) (L j (L i u)) U := fun _ hz => hLL j i _ hz
    unfold weightedComm
    rw [prod_sub_left hs hp t ((ha i).L j) (((hu.L i).L j).adj hp t i) (hu.L j),
      hip j (ha i) (hu.L j), prod_comm _ _ _ (adj ψ t i (L j (L i u))) _,
      ← hip i (hu.L j) ((hu.L i).L j),
      prod_congr hs ψ t hc (Set.eqOn_refl _ _), prod_self]
    apply sub_le_self
    exact integral_nonneg (fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))) ?_
  have hsum (i : Bool) :
      ∑ j, prod μ ψ t (a i) (a j) = prod μ ψ t (a i) (A ψ t u) := by
    rw [Fintype.sum_bool, add_comm, ← prod_add_right hs hp t (ha i) (ha false) (ha true)]
    rfl
  simp_rw [hsum]
  rw [Fintype.sum_bool, add_comm, ← prod_add_left hs hp t (ha false) (ha true) (hu.A hp t)]
  exact (prod_self μ ψ t (A ψ t u)).le

/-- Uniform coercivity for the weighted tangential Laplacian on equivariant
functions. The commutator gives the lower bound. After two integrations by
parts the remainder is a sum of squared norms of second derivatives. -/
theorem bochner (hs : ∀ᵐ z ∂μ, z ∈ U) (hi : Invariant μ)
    (hp : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z) (hc : Curved n ψ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : Smooth u) (he : Equiv n u) :
    2 * Energy μ ψ t u ≤ Sq μ ψ t (A ψ t u) :=
  (integrate_lower hs hp hc ht hu (fun i j _ hz => L_B_L i j hu he hz)).trans
    (integrate_upper hs hp t hu (fun i _ _ hf hg => ibp hs hi hp t i hf hg)
      (fun i j _ hz => L_L i j hu hz))

end Lee.Phase.Wt

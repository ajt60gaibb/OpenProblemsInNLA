/-
Copyright (c) 2026 The Tau Ceti contributors and the OpenProblemsInNLA contributors.
Released under the Apache License, Version 2.0.
The sampled CAD construction adapts the induction in
TauCeti.Geometry.RealAlgebraic.CAD.Existence and the sector formulas in
TauCeti.Geometry.RealAlgebraic.Stack.Basic.
-/
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.FunProp

open Function Set MvPolynomial TauCeti
open scoped Polynomial

namespace NLA.MI16

/-- Lift a sample point using the roots in its fiber, points beyond the extreme
roots, and midpoints of consecutive roots. Including all pairwise midpoints
avoids having to sort the roots. -/
noncomputable def fiberSamples (roots : Finset ℝ) : Finset ℝ := by
  classical
  exact insert 0
    (roots ∪ (roots.image (· - 1)) ∪ (roots.image (· + 1)) ∪
      ((roots ×ˢ roots).image fun q => (q.1 + q.2) / 2))

noncomputable def sharedRoots {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℝ)[X])
    (x : Fin n → ℝ) : Finset ℝ := by
  classical
  exact G.biUnion fun p => (p.map (eval₂Hom (RingHom.id ℝ) x)).roots.toFinset

/-- An explicit recursive sample set built from Collins projection and univariate roots. -/
noncomputable def samples : (n : ℕ) → Finset (MvPolynomial (Fin n) ℝ) →
    Finset (Fin n → ℝ)
  | 0, _ => {fun i => Fin.elim0 i}
  | n + 1, F => by
    classical
    let G := F.image (finSuccEquiv ℝ n)
    exact (samples n G.collinsProjection).biUnion fun x =>
      (fiberSamples (sharedRoots G x)).image fun t => Fin.cons t x

private theorem root_mem_sharedRoots {n : ℕ}
    {G : Finset (MvPolynomial (Fin n) ℝ)[X]} {C : Set (Fin n → ℝ)}
    (D : Delineation fun (p : G) (x : C) => p.val.map (eval₂Hom (RingHom.id ℝ) x.val))
    (x : C) (i : Fin D.count) : D.root i x ∈ sharedRoots G x.val := by
  classical
  have h := D.biUnion_roots_toFinset_eq x
  have hh : D.root i x ∈ Finset.univ.image (fun j => D.root j x) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [← h] at hh
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hh
  exact Finset.mem_biUnion.mpr ⟨p.val, p.property, hp⟩

private theorem sector_has_sample {X : Type*} {k : ℕ} (θ : Fin k → X → ℝ)
    (x : X) (hm : StrictMono fun i => θ i x) (R : Finset ℝ)
    (hr : ∀ i, θ i x ∈ R) (j : Fin (k + 1)) :
    ∃ t ∈ fiberSamples R, (x, t) ∈ sectorSet θ j := by
  classical
  -- The stack formulas require monotonicity at every base point. Restrict to the fixed fiber.
  have hθ : ∀ u : Unit, Monotone (fun i => θ i x) := fun _ => hm.monotone
  change ∃ t ∈ fiberSamples R, (((), t) ∈ sectorSet (fun i (_ : Unit) => θ i x) j)
  cases k with
  | zero => exact ⟨0, by simp [fiberSamples], by simp⟩
  | succ k =>
    cases j using Fin.cases with
    | zero =>
      refine ⟨θ 0 x - 1, ?_, ?_⟩
      · simp [fiberSamples, Finset.mem_image_of_mem _ (hr 0)]
      · simp [sectorSet_zero hθ]
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        refine ⟨θ (Fin.last k) x + 1, ?_, ?_⟩
        · simp [fiberSamples, hr (Fin.last k)]
        · rw [Fin.succ_last, sectorSet_last hθ]
          simp
      | cast i =>
        refine ⟨(θ i.castSucc x + θ i.succ x) / 2, ?_, ?_⟩
        · have hp : (θ i.castSucc x, θ i.succ x) ∈ R ×ˢ R := by simp [hr]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
        · have h := hm i.castSucc_lt_succ
          rw [sectorSet_castSucc_succ hθ, mem_ofPred_eq]
          constructor <;> linarith

private theorem stack_has_sample {n : ℕ} {C : Set (Fin n → ℝ)}
    {G : Finset (MvPolynomial (Fin n) ℝ)[X]}
    (D : Delineation fun (p : G) (x : C) => p.val.map (eval₂Hom (RingHom.id ℝ) x.val))
    (x : C) {E} (hE : E ∈ stackCells C D.root) :
    ∃ t ∈ fiberSamples (sharedRoots G x.val), Fin.cons t x.val ∈ E := by
  rcases mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨D.root i x, ?_, ⟨(x, D.root i x), by simp, rfl⟩⟩
    classical
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (root_mem_sharedRoots D x i))))
  · obtain ⟨t, ht, hcell⟩ := sector_has_sample D.root x (D.strictMono_root x) _
      (root_mem_sharedRoots D x) j
    exact ⟨t, ht, ⟨(x, t), hcell, rfl⟩⟩

/-- The last coordinate is the optimization variable. It is projected out last. -/
def height : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, x => x (Fin.last n)

private theorem height_tail {n : ℕ} (x : Fin (n + 2) → ℝ) :
    height x = height (Fin.tail x) := rfl

private def HeightProperty {n : ℕ} (E : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ E, (∀ y ∈ E, height y = height x) ∨ ∃ y ∈ E, height x < height y

private theorem heightProperty_stack {n k : ℕ} {C : Set (Fin n → ℝ)}
    {θ : Fin k → C → ℝ} (hθ : ∀ x, StrictMono (fun i => θ i x))
    (hC : HeightProperty C) {E} (hE : E ∈ stackCells C θ) :
    HeightProperty E := by
  intro x hx
  cases n with
  | zero =>
    rcases mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · left
      rintro y ⟨⟨b, t⟩, hb, rfl⟩
      obtain ⟨⟨a, s⟩, ha, rfl⟩ := hx
      have hab : a = b := Subsingleton.elim _ _
      subst b
      have ht : θ i a = t := mem_sectionSet.mp hb
      have hs : θ i a = s := mem_sectionSet.mp ha
      exact ht.symm.trans hs
    · right
      obtain ⟨⟨a, s⟩, ha, rfl⟩ := hx
      have hOpen : IsOpen (Prod.mk () ⁻¹' sectorSet (fun i (_ : Unit) => θ i a) j) :=
        (isOpen_sectorSet (θ := fun i (_ : Unit) => θ i a) (fun _ => continuous_const) j).preimage
          (continuous_const.prodMk continuous_id)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen s ha
      have ht : s + ε / 2 ∈ Metric.ball s ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [show s + ε / 2 - s = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith
      exact ⟨Fin.cons (s + ε / 2) a.val, ⟨(a, s + ε / 2), hball ht, rfl⟩,
        show s < s + ε / 2 by linarith⟩
  | succ n =>
    have hproj := image_tail_of_mem_stackCells hθ hE
    have hxt : Fin.tail x ∈ C := hproj ▸ mem_image_of_mem Fin.tail hx
    rcases hC (Fin.tail x) hxt with heq | ⟨y, hy, hxy⟩
    · left
      intro y hy
      rw [height_tail, height_tail x]
      exact heq _ (hproj ▸ mem_image_of_mem Fin.tail hy)
    · right
      have hy' : y ∈ Fin.tail '' E := hproj.symm ▸ hy
      obtain ⟨z, hz, rfl⟩ := hy'
      exact ⟨z, hz, by simpa only [height_tail] using hxy⟩

/-- Every adapted cell has a sample obtained from its own projection and its fiber roots.
On each cell the last coordinate is either fixed or has no largest value. -/
private theorem exists_sampledCAD (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞, IsCAD n 𝒞 ∧ ∀ E ∈ 𝒞,
      HeightProperty E ∧ (∃ x ∈ samples n F, x ∈ E) ∧
      ∀ f ∈ F, SignInvariant (fun x ↦ eval x f) E := by
  induction n with
  | zero =>
    refine ⟨{univ}, .zero, ?_⟩
    intro E hE
    rw [mem_singleton_iff.mp hE]
    exact ⟨fun _ _ => Or.inl (fun _ _ => rfl),
      ⟨fun i => Fin.elim0 i, by simp [samples], by simp⟩,
      fun f _ => subsingleton_of_subsingleton.signInvariant⟩
  | succ n ih =>
    classical
    let G := F.image (finSuccEquiv ℝ n)
    obtain ⟨𝒟, h𝒟, hbase⟩ := ih G.collinsProjection
    obtain ⟨𝒞, h𝒞, -, hcell⟩ := h𝒟.exists_succ_of_forall_exists_stack
      (fun E => HeightProperty E ∧ (∃ x ∈ samples (n + 1) F, x ∈ E) ∧
        ∀ f ∈ F, SignInvariant (fun x => eval x f) E) fun C hC => by
          obtain ⟨hheight, ⟨x, hxs, hxC⟩, hsign⟩ := hbase C hC
          obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection
            (φ := RingHom.id ℝ) (h𝒟.isConnected hC).isPreconnected fun q hq => by
              simpa only [eval₂_id] using hsign q hq
          refine ⟨D.count, D.root, D.isSemialgebraicStack (h𝒟.isSemialgebraic hC), ?_⟩
          intro E hE
          refine ⟨heightProperty_stack D.strictMono_root hheight hE, ?_, ?_⟩
          · obtain ⟨t, ht, htE⟩ := stack_has_sample D ⟨x, hxC⟩ hE
            exact ⟨Fin.cons t x, Finset.mem_biUnion.mpr
              ⟨x, hxs, Finset.mem_image_of_mem _ ht⟩, htE⟩
          · intro f hf
            simpa only [eval₂_id] using D.signInvariant_eval₂_of_mem_stackCells
              (Finset.mem_image_of_mem _ hf) hE
    exact ⟨𝒞, h𝒞, hcell⟩

def Feasible {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) : Prop :=
  ∀ f ∈ F, eval x f = 0

/-- The only inputs are the polynomial coefficients. -/
noncomputable def candidateHeights {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ)) :
    Finset ℝ := by
  classical
  exact ((samples n F).filter (Feasible F)).image height

theorem greatest_height_mem {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ))
    {x : Fin n → ℝ} (hx : Feasible F x)
    (hmax : ∀ y, Feasible F y → height y ≤ height x) :
    height x ∈ candidateHeights F := by
  classical
  obtain ⟨𝒞, h𝒞, hcells⟩ := exists_sampledCAD n F
  obtain ⟨E, ⟨hE, hxE⟩, -⟩ := h𝒞.isPartition.2 x
  obtain ⟨hheight, ⟨y, hys, hyE⟩, hsign⟩ := hcells E hE
  have hfeas z (hz : z ∈ E) : Feasible F z := by
    intro f hf
    have heq := hsign f hf z hz x hxE
    change SignType.sign (eval z f) = SignType.sign (eval x f) at heq
    rw [hx f hf, sign_zero, sign_eq_zero_iff] at heq
    exact heq
  rcases hheight x hxE with heq | ⟨z, hz, hlt⟩
  · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hys, hfeas y hyE⟩, heq y hyE⟩
  · exact (not_lt_of_ge (hmax z (hfeas z hz)) hlt).elim

theorem candidate_height_feasible {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ))
    {r : ℝ} (hr : r ∈ candidateHeights F) : ∃ x, Feasible F x ∧ height x = r := by
  classical
  obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
  exact ⟨x, (Finset.mem_filter.mp hx).2, hxr⟩

end NLA.MI16

open MvPolynomial
open scoped Matrix

namespace NLA.MI16

variable {n : ℕ}

abbrev Entries (n : ℕ) := Bool × (Fin n × Fin n)
abbrev SpaceSize (n : ℕ) := Fintype.card (Entries n)
abbrev Vars (n : ℕ) := Fin (SpaceSize n + 1)
abbrev CPoly (n : ℕ) := MvPolynomial (Vars n) ℂ
abbrev RPoly (n : ℕ) := MvPolynomial (Vars n) ℝ
abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def indices (n : ℕ) := Fintype.equivFin (Entries n)
noncomputable def coord (b : Bool) (i j : Fin n) : Vars n := ((indices n) (b, i, j)).castSucc

noncomputable def unpack (x : Vars n → ℝ) : CMat n :=
  fun i j => ⟨x (coord false i j), x (coord true i j)⟩

noncomputable def pack (U : CMat n) (t : ℝ) : Vars n → ℝ :=
  Fin.lastCases t fun k =>
    let e := (indices n).symm k
    if e.1 then (U e.2.1 e.2.2).im else (U e.2.1 e.2.2).re

@[simp] theorem unpack_pack (U : CMat n) (t : ℝ) : unpack (pack U t) = U := by
  ext i j
  simp [unpack, pack, coord]

@[simp] theorem pack_last (U : CMat n) (t : ℝ) : pack U t (Fin.last (SpaceSize n)) = t := by
  simp [pack]

private noncomputable def complexEval (x : Vars n → ℝ) : CPoly n →+* ℂ :=
  eval₂Hom (RingHom.id ℂ) (fun i => (x i : ℂ))

private noncomputable def projectCoeff (part : ℂ → ℝ) (p : CPoly n) : RPoly n :=
  ∑ m ∈ p.support, monomial m (part (p.coeff m))

private theorem eval_projectCoeff_re (x : Vars n → ℝ) (p : CPoly n) :
    eval x (projectCoeff Complex.re p) = (complexEval x p).re := by
  rw (occs := .pos [2]) [p.as_sum]
  simp only [projectCoeff, map_sum, eval_monomial, complexEval, coe_eval₂Hom, eval₂_monomial,
    RingHom.id_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have h : m.prod (fun i e => ((x i : ℂ) ^ e)) =
      ((m.prod (fun i e => x i ^ e) : ℝ) : ℂ) := by
    rw [Finsupp.prod, Finsupp.prod, Complex.ofReal_prod]
    simp
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem eval_projectCoeff_im (x : Vars n → ℝ) (p : CPoly n) :
    eval x (projectCoeff Complex.im p) = (complexEval x p).im := by
  rw (occs := .pos [2]) [p.as_sum]
  simp only [projectCoeff, map_sum, eval_monomial, complexEval, coe_eval₂Hom, eval₂_monomial,
    RingHom.id_apply, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have h : m.prod (fun i e => ((x i : ℂ) ^ e)) =
      ((m.prod (fun i e => x i ^ e) : ℝ) : ℂ) := by
    rw [Finsupp.prod, Finsupp.prod, Complex.ofReal_prod]
    simp
  rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private noncomputable def formalU (n : ℕ) : Matrix (Fin n) (Fin n) (CPoly n) :=
  fun i j => X (coord false i j) + C Complex.I * X (coord true i j)

private noncomputable def formalAdjoint (n : ℕ) : Matrix (Fin n) (Fin n) (CPoly n) :=
  fun i j => X (coord false j i) - C Complex.I * X (coord true j i)

@[simp] private theorem formalU_eval (x : Vars n → ℝ) :
    (formalU n).map (complexEval x) = unpack x := by
  ext i j
  apply Complex.ext <;> simp [formalU, unpack, complexEval, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im]

@[simp] private theorem formalAdjoint_eval (x : Vars n → ℝ) :
    (formalAdjoint n).map (complexEval x) = (unpack x).conjTranspose := by
  ext i j
  apply Complex.ext <;> simp [formalAdjoint, unpack, complexEval, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im]

def Unitary (U : CMat n) : Prop := U.conjTranspose * U = 1

noncomputable def orbit (spectrum : Fin n → ℝ) (U : CMat n) : CMat n :=
  U.conjTranspose * Matrix.diagonal (fun i => (spectrum i : ℂ)) * U

noncomputable def objective (spectrum : Fin n → ℝ) (U : CMat n) : ℝ :=
  (orbit spectrum U).permanent.re

private noncomputable def formalResidual (n : ℕ) : Matrix (Fin n) (Fin n) (CPoly n) :=
  formalAdjoint n * formalU n - 1

private theorem formalResidual_eval (x : Vars n → ℝ) :
    (formalResidual n).map (complexEval x) = (unpack x).conjTranspose * unpack x - 1 := by
  simp [formalResidual, Matrix.map_sub, Matrix.map_mul, Matrix.map_one]

private noncomputable def formalObjective (spectrum : Fin n → ℝ) : CPoly n :=
  (formalAdjoint n * Matrix.diagonal (fun i => C (spectrum i : ℂ)) * formalU n).permanent

private theorem formalObjective_eval (x : Vars n → ℝ) (spectrum : Fin n → ℝ) :
    complexEval x (formalObjective spectrum) = (orbit spectrum (unpack x)).permanent := by
  have hd : (Matrix.diagonal (fun i : Fin n => C (spectrum i : ℂ))).map (complexEval x) =
      Matrix.diagonal (fun i => (spectrum i : ℂ)) := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr
    funext i
    simp [complexEval]
  simp [formalObjective, orbit, Matrix.map_permanent, Matrix.map_mul, hd]

private noncomputable def auxiliaryEq (spectrum : Fin n → ℝ) : RPoly n :=
  X (Fin.last (SpaceSize n)) - projectCoeff Complex.re (formalObjective spectrum)

private noncomputable def residualEq (v : Entries n) : RPoly n :=
  projectCoeff (if v.1 then Complex.im else Complex.re) (formalResidual n v.2.1 v.2.2)

/-- Real equations describing the graph of the permanent over the complex unitary group. -/
noncomputable def equations (spectrum : Fin n → ℝ) : Finset (RPoly n) := by
  classical
  exact insert (auxiliaryEq spectrum) (Finset.univ.image residualEq)

theorem equations_spec (spectrum : Fin n → ℝ) (x : Vars n → ℝ) :
    (∀ f ∈ equations spectrum, eval x f = 0) ↔
    Unitary (unpack x) ∧ x (Fin.last (SpaceSize n)) = objective spectrum (unpack x) := by
  classical
  have hobj : eval x (auxiliaryEq spectrum) =
      x (Fin.last (SpaceSize n)) - objective spectrum (unpack x) := by
    simp [auxiliaryEq, eval_projectCoeff_re, formalObjective_eval, objective]
  have hres (i j : Fin n) (part : Bool) :
      eval x (residualEq (part, i, j)) =
        (if part then Complex.im else Complex.re)
          (((unpack x).conjTranspose * unpack x - 1) i j) := by
    have hm := congrArg (fun M : CMat n => M i j) (formalResidual_eval x)
    cases part <;> simp only [residualEq, ite_true, ite_false, Bool.false_eq_true,
      eval_projectCoeff_re, eval_projectCoeff_im] <;> exact congrArg _ hm
  simp only [equations, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨?_, sub_eq_zero.mp (hobj ▸ h _ (Or.inl rfl))⟩
    apply sub_eq_zero.mp
    ext i j
    apply Complex.ext
    · have hz := h (residualEq (false, i, j)) (Or.inr ⟨(false, i, j), rfl⟩)
      rw [hres i j false] at hz
      exact hz
    · have hz := h (residualEq (true, i, j)) (Or.inr ⟨(true, i, j), rfl⟩)
      rw [hres i j true] at hz
      exact hz
  · rintro ⟨hU, ht⟩ f (rfl | ⟨⟨b, i, j⟩, rfl⟩)
    · rwa [hobj, sub_eq_zero]
    · change (unpack x).conjTranspose * unpack x = 1 at hU
      cases b <;> simp [hres, hU]

theorem objective_real (spectrum : Fin n → ℝ) (U : CMat n) :
    (orbit spectrum U).permanent = (objective spectrum U : ℂ) := by
  have hH : (orbit spectrum U).conjTranspose = (orbit spectrum U) := by
    have hd : star (fun i : Fin n => (spectrum i : ℂ)) = fun i => (spectrum i : ℂ) := by
      funext i
      simp [Pi.star_apply]
    simp [orbit, Matrix.conjTranspose_mul, Matrix.mul_assoc, hd]
  have hh : star (orbit spectrum U).permanent = (orbit spectrum U).permanent := by
    change (starRingEnd ℂ) (orbit spectrum U).permanent = (orbit spectrum U).permanent
    rw [Matrix.map_permanent (starRingEnd ℂ), ← Matrix.permanent_transpose]
    exact congrArg Matrix.permanent hH
  have him := congrArg Complex.im hh
  change -(orbit spectrum U).permanent.im = (orbit spectrum U).permanent.im at him
  apply Complex.ext
  · simp [objective]
  · simp only [Complex.ofReal_im]
    linarith

theorem orbit_max (spectrum : Fin n → ℝ) :
    ∃ U, Unitary U ∧ ∀ V, Unitary V → objective spectrum V ≤ objective spectrum U := by
  let S : Set (CMat n) := unitary (CMat n)
  have hS : IsCompact S := Matrix.isCompact_unitary
  have hmem (U : CMat n) : U ∈ S ↔ Unitary U := by
    exact Matrix.mem_unitaryGroup_iff'
  have hn : S.Nonempty := ⟨1, (hmem 1).2 (by simp [Unitary])⟩
  have hf : Continuous (objective spectrum) := by
    apply Complex.continuous_re.comp
    unfold orbit
    simp only [Matrix.permanent]
    fun_prop
  obtain ⟨U, hU, hmax⟩ := hS.exists_isMaxOn hn hf.continuousOn
  exact ⟨U, (hmem U).1 hU, fun V hV => hmax ((hmem V).2 hV)⟩

end NLA.MI16


namespace NLA.MI16

/-- Greatest height among feasible samples, constructed by ring arithmetic,
real-root extraction in one variable, and finite comparisons. -/
noncomputable def answer {n : ℕ} (spectrum : Fin n → ℝ) : ℝ := by
  classical
  let values := candidateHeights (equations spectrum)
  exact if h : values.Nonempty then values.max' h else 0

/-- An exact finite algebraic determination of the permanent maximum.
The algorithm works for all real spectra, in particular for the prescribed
nonnegative spectra in every order at least one. -/
theorem exact_permanent_maximum {n : ℕ} (spectrum : Fin n → ℝ) :
    (∃ U : CMat n, U.conjTranspose * U = 1 ∧
      (orbit spectrum U).permanent = (answer spectrum : ℂ)) ∧
    ∀ V : CMat n, V.conjTranspose * V = 1 →
      (orbit spectrum V).permanent.im = 0 ∧
      (orbit spectrum V).permanent.re ≤ answer spectrum := by
  classical
  obtain ⟨U, hU, hmax⟩ := orbit_max spectrum
  let z := pack U (objective spectrum U)
  have hz : Feasible (equations spectrum) z := (equations_spec spectrum z).2 (by
    simp [z, hU])
  have hzh : height z = objective spectrum U := pack_last _ _
  have hbound y (hy : Feasible (equations spectrum) y) :
      height y ≤ objective spectrum U := by
    obtain ⟨hUy, ht⟩ := (equations_spec spectrum y).1 hy
    change y (Fin.last (SpaceSize n)) ≤ objective spectrum U
    rw [ht]
    exact hmax _ hUy
  have hUmem : objective spectrum U ∈ candidateHeights (equations spectrum) := by
    rw [← hzh]
    exact greatest_height_mem _ hz (fun y hy => hzh ▸ hbound y hy)
  have hn : (candidateHeights (equations spectrum)).Nonempty := ⟨_, hUmem⟩
  have hans : answer spectrum = objective spectrum U := by
    rw [answer, dite_eq_left hn]
    apply le_antisymm
    · obtain ⟨y, hy, hyt⟩ := candidate_height_feasible _
        (Finset.max'_mem (candidateHeights (equations spectrum)) hn)
      rw [← hyt]
      exact hbound y hy
    · exact Finset.le_max' _ _ hUmem
  refine ⟨⟨U, hU, ?_⟩, fun V hV => ⟨?_, ?_⟩⟩
  · rw [hans, objective_real]
  · rw [objective_real]
    exact Complex.ofReal_im _
  · rw [hans]
    exact hmax V hV

#print axioms exact_permanent_maximum

end NLA.MI16

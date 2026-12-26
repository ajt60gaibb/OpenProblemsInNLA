import NLA.Proofs.AV01.FeasibleRegion
import Mathlib.Analysis.Convex.Topology

/-! The geometric converse of Colbrook's characterization. A connected-cube
argument gives the sign patterns without using a polytope vertex theorem. -/

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.Proofs.AV01

open NLA.Computation.BinaryEncoding
open NLA.Statements.AV01
open Filter Matrix Set

private theorem exists_boundary_along_line {n : ℕ} (u z : Fin n → ℝ) (hu : ∀ j, 0 < u j)
    (hz : z ≠ 0) :
    ∃ t : ℝ, (∀ j, 0 ≤ u j + t * z j) ∧ ∃ i, u i + t * z i = 0 := by
  classical
  have step (v : Fin n → ℝ) (hv : ∃ i, v i < 0) :
      ∃ t : ℝ, (∀ j, 0 ≤ u j + t * v j) ∧ ∃ i, u i + t * v i = 0 := by
    let candidates := Finset.univ.filter (fun j => v j < 0)
    let ratio (j : Fin n) := u j / (-v j)
    have hc : candidates.Nonempty := by
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let vals := candidates.image ratio
    have hvals : vals.Nonempty := Finset.image_nonempty.mpr hc
    let t := vals.min' hvals
    obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
    have hvi : v i < 0 := (Finset.mem_filter.mp hi).2
    have ht : 0 < t := by
      rw [← show ratio i = t from hit]
      exact div_pos (hu i) (neg_pos.mpr hvi)
    refine ⟨t, fun j => ?_, i, ?_⟩
    · by_cases hj : v j < 0
      · have hjc : j ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hjv : ratio j ∈ vals := Finset.mem_image_of_mem ratio hjc
        have hle : t * (-v j) ≤ u j :=
          (le_div_iff₀ (neg_pos.mpr hj)).mp (Finset.min'_le vals (ratio j) hjv)
        linarith
      · exact add_nonneg (hu j).le (mul_nonneg ht.le (le_of_not_gt hj))
    · have ht' : t = u i / (-v i) := hit.symm
      have hm := (eq_div_iff (neg_pos.mpr hvi).ne').mp ht'
      linarith
  by_cases hn : ∃ i, z i < 0
  · exact step z hn
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    have hzi : 0 < z i :=
      lt_of_le_of_ne (le_of_not_gt (fun h => hn ⟨i, h⟩)) hi.symm
    obtain ⟨t, ht, j, hj⟩ := step (-z) ⟨i, neg_neg_of_pos hzi⟩
    exact ⟨-t, fun i => by simpa only [Pi.neg_apply, neg_mul, mul_neg] using ht i,
      j, by simpa only [Pi.neg_apply, neg_mul, mul_neg] using hj⟩

private theorem det_ne_zero_of_feasible {a : AVInput}
    (hstrict : ∀ y ∈ feasibleRegion a, ∀ i, 0 < slack a y i)
    {d u : Fin a.n → ℝ} (hd : InCube d) (hu : ∀ i, 0 ≤ u i)
    (hu_eq : (signedMatrix a d).mulVec u = realRhs a) : (signedMatrix a d).det ≠ 0 := by
  have hpos (i : Fin a.n) : 0 < u i := by
    have h := hstrict _ (signedVector_mem_region hd hu hu_eq) i
    rwa [slack_eq_of_signed_equation hu_eq] at h
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  by_contra hvne
  let z : Fin a.n → ℝ := v - w
  have hz : (signedMatrix a d).mulVec z = 0 := by
    change (signedMatrix a d).mulVec (v - w) = 0
    rw [Matrix.mulVec_sub, hvw, sub_self]
  obtain ⟨t, ht, i, hi⟩ := exists_boundary_along_line u z hpos (sub_ne_zero.mpr hvne)
  let u' := u + t • z
  have hu' : (signedMatrix a d).mulVec u' = realRhs a := by
    change (signedMatrix a d).mulVec (u + t • z) = realRhs a
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz, smul_zero, add_zero, hu_eq]
  have hu_nonneg (j : Fin a.n) : 0 ≤ u' j := ht j
  have hr := hstrict _ (signedVector_mem_region hd hu_nonneg hu') i
  rw [slack_eq_of_signed_equation hu'] at hr
  change 0 < u i + t * z i at hr
  exact hr.ne' hi

private abbrev CubePoint (n : ℕ) := ↥(signCube n)

private def admissibleParameters (a : AVInput) : Set (CubePoint a.n) :=
  {d | ∃ u : Fin a.n → ℝ, (∀ i, 0 ≤ u i) ∧
    (signedMatrix a d.val).mulVec u = realRhs a}

private theorem isClosed_admissibleParameters (a : AVInput) (hc : IsCompact (feasibleRegion a)) :
    IsClosed (admissibleParameters a) := by
  let : CompactSpace (CubePoint a.n) := isCompact_iff_compactSpace.mp (isCompact_signCube a.n)
  let graph : Set ((CubePoint a.n) × (Fin a.n → ℝ)) :=
    {p | signedVector p.1.val (slack a p.2) = p.2}
  have hgraph : IsClosed graph := by
    apply isClosed_eq _ continuous_snd
    exact continuous_signedVector.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_slack a).comp continuous_snd))
  have hi : Prod.fst '' ((Set.univ ×ˢ feasibleRegion a) ∩ graph) = admissibleParameters a := by
    ext d
    constructor
    · rintro ⟨⟨d', y⟩, ⟨⟨_, hy⟩, hg⟩, rfl⟩
      have hdu : signedVector d'.val (slack a y) = y := hg
      refine ⟨slack a y, fun i => (abs_nonneg _).trans (hy i), ?_⟩
      rw [signedMatrix_mulVec, hdu]
      exact sub_add_cancel _ _
    · rintro ⟨u, hu, hb⟩
      let y := signedVector d.val u
      have hy : y ∈ feasibleRegion a := signedVector_mem_region d.property hu hb
      refine ⟨(d, y), ⟨⟨Set.mem_univ _, hy⟩, ?_⟩, rfl⟩
      change signedVector d.val (slack a y) = y
      rw [slack_eq_of_signed_equation hb]
  rw [← hi]
  exact (((isCompact_univ.prod hc).inter_right hgraph).image continuous_fst).isClosed

private theorem isOpen_admissibleParameters (a : AVInput)
    (hstrict : ∀ y ∈ feasibleRegion a, ∀ i, 0 < slack a y i) :
    IsOpen (admissibleParameters a) := by
  rw [isOpen_iff_eventually]
  intro d hd
  obtain ⟨u, hu, hb⟩ := hd
  have hdet := det_ne_zero_of_feasible hstrict d.property hu hb
  have hpos (i : Fin a.n) : 0 < cramerSolution a d.val i := by
    rw [← eq_cramerSolution hdet hb]
    have h := hstrict _ (signedVector_mem_region d.property hu hb) i
    rwa [slack_eq_of_signed_equation hb] at h
  have hdetc : Continuous (fun e : CubePoint a.n => (signedMatrix a e.val).det) :=
    (continuous_det_signedMatrix a).comp continuous_subtype_val
  have hnz : ∀ᶠ e : CubePoint a.n in nhds d, (signedMatrix a e.val).det ≠ 0 :=
    hdetc.continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds hdet)
  have hc : ContinuousAt (fun e : CubePoint a.n => cramerSolution a e.val) d :=
    (continuousAt_cramerSolution hdet).comp continuousAt_subtype_val
  have hpo : ∀ᶠ e : CubePoint a.n in nhds d, ∀ i, 0 < cramerSolution a e.val i :=
    Filter.eventually_all.mpr fun i =>
      ((continuous_apply i).continuousAt.comp hc).eventually (isOpen_Ioi.mem_nhds (hpos i))
  filter_upwards [hnz, hpo] with e hdet' hpos'
  exact ⟨cramerSolution a e.val, fun i => (hpos' i).le, cramerSolution_solves hdet'⟩

private theorem signCube_isPreconnected (n : ℕ) : IsPreconnected (signCube n) := by
  have hs : signCube n = Set.univ.pi (fun _ : Fin n => Set.Icc (-1 : ℝ) 1) := by
    ext d
    simp [signCube, InCube, Pi.le_def, forall_and]
  rw [hs]
  exact (convex_pi (fun _ _ => convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1)).isPreconnected

private theorem all_parameters_admissible {a : AVInput} (hb : ∀ i, 0 < realRhs a i)
    (hc : IsCompact (feasibleRegion a))
    (hstrict : ∀ y ∈ feasibleRegion a, ∀ i, 0 < slack a y i) :
    ∀ d : CubePoint a.n, d ∈ admissibleParameters a := by
  let : PreconnectedSpace (CubePoint a.n) := isPreconnected_iff_preconnectedSpace.mp
    (signCube_isPreconnected a.n)
  have hcl : IsClopen (admissibleParameters a) :=
    ⟨isClosed_admissibleParameters a hc, isOpen_admissibleParameters a hstrict⟩
  have hn : (admissibleParameters a).Nonempty := by
    have hzero : (0 : Fin a.n → ℝ) ∈ signCube a.n := by
      change InCube (0 : Fin a.n → ℝ)
      intro i
      norm_num
    refine ⟨⟨0, hzero⟩, realRhs a, fun i => (hb i).le, ?_⟩
    change (signedMatrix a 0).mulVec (realRhs a) = realRhs a
    simp [signedMatrix]
  rw [hcl.eq_univ hn]
  exact Set.mem_univ

/-- The geometric predicate is equivalent to the exact finite cardinality
in the reviewed statement, without spectral or regularity assumptions. -/
theorem feasible_characterization {a : AVInput} :
    HasExactSolutionCount a ↔
      (∀ i, 0 < realRhs a i) ∧ IsCompact (feasibleRegion a) ∧
      (∀ y ∈ feasibleRegion a, ∀ i, 0 < slack a y i) := by
  refine ⟨feasible_characterization_forward, ?_⟩
  rintro ⟨hb, hc, hstrict⟩
  apply orthant_criterion_backward
  · intro x hx i
    have he := isSolution_iff_abs_eq_slack.mp hx
    have hh := hstrict x (fun j => (he j).le) i
    rw [← he i] at hh
    exact abs_pos.mp hh
  · intro s
    have hd : InCube (signValue s) := by
      intro i
      cases hs : s i <;> norm_num [signValue, hs]
    obtain ⟨u, hu, he⟩ := all_parameters_admissible hb hc hstrict ⟨signValue s, hd⟩
    have hdet := det_ne_zero_of_feasible hstrict hd hu he
    refine ⟨signedVector (signValue s) u, ⟨orthant_of_nonnegative_signed_solution s hu he,
      signedVector_in_orthant s hu⟩, ?_⟩
    intro y hy
    have hyu := eq_cramerSolution hdet (abs_solves_signed_matrix hy.1 hy.2)
    have huu := eq_cramerSolution hdet he
    rw [← signedVector_abs hy.2, hyu, ← huu]

#assert_trust kernel feasible_characterization
#print axioms feasible_characterization

end NLA.Proofs.AV01

import Lee.WpDef
import Lee.WtDiff

/-!
Tangential derivatives of a finite sum of squared norms of homogeneous
functions. The mixed derivative has one scalar correction on the diagonal.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Phase.Wt
open Complex
open scoped ContDiff ComplexConjugate

variable {ι : Type} [Fintype ι] {N : ℕ} {f : ι → F}

private theorem diff_pair {g : ι → F} (z : X)
    (hf : ∀ k, DifferentiableAt ℝ (f k) z) (hg : ∀ k, DifferentiableAt ℝ (g k) z) :
    DifferentiableAt ℝ (fun x => ∑ k, f k x * conj (g k x)) z :=
  DifferentiableAt.fun_sum fun k _ =>
    (hf k).mul (conjCLE.differentiableAt.comp z (hg k))

private theorem L_pair {g : ι → F} (j : Bool) (z : X)
    (hf : ∀ k, DifferentiableAt ℝ (f k) z) (hg : ∀ k, DifferentiableAt ℝ (g k) z) :
    L j (fun x => ∑ k, f k x * conj (g k x)) z =
      ∑ k, (L j (f k) z * conj (g k z) + f k z * conj (B j (g k) z)) := by
  have hc (k : ι) : DifferentiableAt ℝ (fun x => conj (g k x)) z :=
    conjCLE.differentiableAt.comp z (hg k)
  have he : L j (fun x => ∑ k, f k x * conj (g k x)) z =
      ∑ k, L j (fun x => f k x * conj (g k x)) z := by
    have hs (k : ι) (_ : k ∈ Finset.univ) :
        DifferentiableAt ℝ (fun x => f k x * conj (g k x)) z := (hf k).mul (hc k)
    simp only [L, fderiv_fun_sum hs, sum_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_div]
  rw [he]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← L_conj]
  simp only [L, fderiv_fun_mul (hf k) (hc k), add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem sumSq_as_pair (f : ι → F) :
    cplx (sumSq f) = fun z => ∑ k, f k z * conj (f k z) := by
  ext1 z
  simp only [cplx, sumSq, Complex.ofReal_sum, mul_conj, normSq_eq_norm_sq]

omit [Fintype ι] in
private theorem diff_good (hf : ∀ k, Good N (f k)) (z : X) (k : ι) :
    DifferentiableAt ℝ (f k) z :=
  ((hf k).smooth.differentiable (by simp)) z

theorem diff_sumSq (hf : ∀ k, Good N (f k)) (z : X) :
    DifferentiableAt ℝ (sumSq f) z := by
  have h := diff_pair z (diff_good hf z) (diff_good hf z)
  rw [← sumSq_as_pair] at h
  have hh := Complex.reCLM.differentiableAt.comp z h
  simpa only [Function.comp_def, cplx, Complex.reCLM_apply, Complex.ofReal_re] using hh

theorem diff_B_sumSq (hf : ∀ k, Good N (f k)) (i : Bool) (z : X) :
    DifferentiableAt ℝ (fun z => ∑ k, B i (f k) z * conj (f k z)) z :=
  diff_pair (f := fun k => B i (f k)) z
    (fun k => ((hf k).bsmooth i).differentiable (by simp) z) (diff_good hf z)

theorem L_sumSq (hf : ∀ k, Good N (f k)) (j : Bool) (z : X) :
    L j (cplx (sumSq f)) z = ∑ k, f k z * conj (B j (f k) z) := by
  rw [sumSq_as_pair, L_pair j z (diff_good hf z) (diff_good hf z)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hf k).lzero, zero_mul, zero_add]

theorem B_sumSq (hf : ∀ k, Good N (f k)) (i : Bool) (z : X) :
    B i (cplx (sumSq f)) z = ∑ k, B i (f k) z * conj (f k z) := by
  have h : (fun x => conj (cplx (sumSq f) x)) = cplx (sumSq f) := by
    ext1 x
    exact conj_ofReal _
  rw [B, h, L_sumSq hf, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, starRingEnd_apply, star_star]
  exact mul_comm _ _

theorem LB_sumSq (hf : ∀ k, Good N (f k)) (i j : Bool) (z : X) (hz : z ∈ U) :
    L j (fun x => ∑ k, B i (f k) x * conj (f k x)) z =
      (∑ k, B i (f k) z * conj (B j (f k) z)) -
        (if i=j then (N:ℂ) else 0) * (sumSq f z : ℂ) := by
  have hs : (sumSq f z : ℂ) = ∑ k, f k z * conj (f k z) :=
    congrFun (sumSq_as_pair f) z
  have hd (k : ι) : DifferentiableAt ℝ (B i (f k)) z :=
    ((hf k).bsmooth i).differentiable (by simp) z
  rw [L_pair (f := fun k => B i (f k)) j z hd (diff_good hf z), hs,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hf k).lb i j z hz]
  ring

end Lee.Phase.Wt

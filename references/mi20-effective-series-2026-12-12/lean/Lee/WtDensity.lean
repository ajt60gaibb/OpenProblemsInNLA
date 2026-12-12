import Lee.WtCompact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Density of monomials of prescribed weights on the product of two unit spheres.
Stone–Weierstrass first gives an unrestricted polynomial. Finite cyclic
averages then keep the desired two weights and preserve the uniform error.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Phase.Wt
open Filter Topology
open scoped ComplexConjugate

private def allMon : Set F :=
  {u | ∃ a b c d e k g h : ℕ, u = mon a b c d e k g h}

private def wtMon (n : ℕ) : Set F :=
  {u | ∃ a b c d e k g h : ℕ, a+b = n+c+d ∧ e+k = n+g+h ∧ u = mon a b c d e k g h}

private abbrev bank := Submodule.span ℂ allMon

private theorem bank_mon (a b c d e k g h : ℕ) :
    mon a b c d e k g h ∈ bank :=
  Submodule.subset_span ⟨a,b,c,d,e,k,g,h,rfl⟩

private theorem bank_mul {u v : F} (hu : u ∈ bank) (hv : v ∈ bank) : u*v ∈ bank := by
  induction hu,hv using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,b,c,d,e,k,g,h,rfl⟩ := hx
    obtain ⟨a',b',c',d',e',k',g',h',rfl⟩ := hy
    refine Eq.mp (congrArg (fun f => f ∈ bank) ?_)
      (bank_mon (a+a') (b+b') (c+c') (d+d') (e+e') (k+k') (g+g') (h+h'))
    funext z
    simp only [Pi.mul_apply, mon, oneMon, pow_add]
    ac_rfl
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hx hy => rw [add_mul]; exact bank.add_mem hx hy
  | add_right _ _ _ _ _ _ hx hy => rw [mul_add]; exact bank.add_mem hx hy
  | smul_left r _ _ _ _ hx => rw [smul_mul_assoc]; exact bank.smul_mem r hx
  | smul_right r _ _ _ _ hx => rw [mul_smul_comm]; exact bank.smul_mem r hx

private theorem bank_star {u : F} (hu : u ∈ bank) : star u ∈ bank := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,c,d,e,k,g,h,rfl⟩ := hx
    have he : star (mon a b c d e k g h) = mon c d a b g h e k := by
      funext z
      simp only [Pi.star_apply, Complex.star_def, mon, oneMon, map_mul, map_pow,
        starRingEnd_self_apply]
      ac_rfl
    rw [he]
    exact bank_mon _ _ _ _ _ _ _ _
  | zero => simp
  | add _ _ _ _ hx hy => rw [star_add]; exact bank.add_mem hx hy
  | smul r _ _ hx => rw [star_smul]; exact bank.smul_mem _ hx

private theorem bank_const (r : ℂ) : (fun _ : X => r) ∈ bank := by
  have he : (fun _ : X => r) = r • mon 0 0 0 0 0 0 0 0 := by
    funext z
    simp [mon,oneMon]
  rw [he]
  exact bank.smul_mem _ (bank_mon _ _ _ _ _ _ _ _)

private def bankAlg : StarSubalgebra ℂ C(U,ℂ) where
  carrier := {u | ∃ f ∈ bank, ∀ z : U, u z = f z}
  mul_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨_,bank_mul hf hg,fun z => by simp only [ContinuousMap.mul_apply,hu,hv,Pi.mul_apply]⟩
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨_,bank.add_mem hf hg,fun z => by simp only [ContinuousMap.add_apply,hu,hv,Pi.add_apply]⟩
  algebraMap_mem' := fun r => ⟨_,bank_const r,fun _ => rfl⟩
  star_mem' := by
    rintro u ⟨f,hf,hu⟩
    exact ⟨_,bank_star hf,fun z => by simp only [ContinuousMap.star_apply,hu,Pi.star_apply]⟩

private theorem bank_separates : bankAlg.SeparatesPoints := by
  intro x y hxy
  by_contra hn
  have he (f : F) (hf : f ∈ bank) (hc : Continuous f) : f x = f y := by
    by_contra h
    let u : C(U,ℂ) := ⟨fun z => f z, hc.comp continuous_subtype_val⟩
    have hm : u ∈ bankAlg := ⟨f,hf,fun _ => rfl⟩
    exact hn ⟨_,⟨u,hm,rfl⟩,h⟩
  apply hxy
  apply Subtype.ext
  apply Prod.ext <;> apply Prod.ext
  · simpa [mon,oneMon] using he _ (bank_mon 1 0 0 0 0 0 0 0) (by unfold mon oneMon; fun_prop)
  · simpa [mon,oneMon] using he _ (bank_mon 0 1 0 0 0 0 0 0) (by unfold mon oneMon; fun_prop)
  · simpa [mon,oneMon] using he _ (bank_mon 0 0 0 0 1 0 0 0) (by unfold mon oneMon; fun_prop)
  · simpa [mon,oneMon] using he _ (bank_mon 0 0 0 0 0 1 0 0) (by unfold mon oneMon; fun_prop)

private theorem bank_dense (hU : IsCompact U) {u : F} (hc : ContinuousOn u U) {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ bank, ∀ z ∈ U, ‖u z-p z‖ ≤ ε := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let g : C(U,ℂ) := ⟨_,hc.domRestrict⟩
  have hg : g ∈ closure (bankAlg : Set C(U,ℂ)) := by
    change g ∈ bankAlg.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ bank_separates]
    trivial
  obtain ⟨q,hq,hd⟩ := Metric.mem_closure_iff.mp hg ε he
  obtain ⟨p,hp,hpq⟩ := (show ∃ p ∈ bank, ∀ z : U, q z = p z from hq)
  refine ⟨p,hp,fun z hz => ?_⟩
  have hh := (ContinuousMap.dist_apply_le_dist (f:=g) (g:=q) ⟨z,hz⟩).trans hd.le
  rw [dist_eq_norm, hpq] at hh
  exact hh

private def root (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
private def phase (k n i : ℕ) : ℂ := conj ((root k ^ i)^n)

/-- Finite averaging avoids any requirement on Haar measures. -/
private def average (n k : ℕ) (u : F) : F := fun z =>
  (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
    (phase k n i * phase k n j) * u (root k ^ i • z.1, root k ^ j • z.2)) / ((k:ℂ)*k)

private theorem root_unit {k : ℕ} (hk : 0 < k) (i : ℕ) : ‖root k ^ i‖ = 1 := by
  rw [norm_pow, show ‖root k‖=1 from (Complex.isPrimitiveRoot_exp k hk.ne').norm'_eq_one hk.ne',
    one_pow]

private theorem phase_unit {k : ℕ} (hk : 0 < k) (n i : ℕ) : ‖phase k n i‖ = 1 := by
  rw [phase, Complex.norm_conj, norm_pow, root_unit hk, one_pow]

private theorem norm_cancel (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private theorem phase_cancel {k : ℕ} (hk : 0 < k) (n i : ℕ) :
    phase k n i * (root k ^ i)^n = 1 := by
  rw [phase, mul_comm]
  exact norm_cancel _ (by rw [norm_pow,root_unit hk,one_pow])

private theorem root_sum_vanish {k u v : ℕ}
    (hu : u < k) (hv : v < k) (he : u ≠ v) :
    ∑ i ∈ Finset.range k, (root k ^ i)^u * conj ((root k ^ i)^v) = 0 := by
  have hk : 0 < k := Nat.zero_lt_of_lt hu
  have hr : IsPrimitiveRoot (root k) k := Complex.isPrimitiveRoot_exp k hk.ne'
  let r := root k ^ u * conj (root k ^ v)
  have heq : r ^ k = 1 := by
    rw [show r = _ from rfl, mul_pow, ← map_pow, pow_right_comm _ u, pow_right_comm _ v,
        hr.pow_eq_one, one_pow, one_pow, map_one, mul_one]
  have hne : r ≠ 1 := by
    intro h
    apply he
    apply hr.pow_inj hu hv
    have hc := norm_cancel _ (root_unit hk v)
    exact mul_right_cancel₀ (show conj (root k ^ v) ≠ 0 from
      (right_ne_zero_of_mul_eq_one hc)) (h.trans hc.symm)
  have hf (i : ℕ) : (root k ^ i)^u * conj ((root k ^ i)^v) = r ^ i := by
    rw [pow_right_comm _ i u, pow_right_comm _ i v, map_pow]
    simp only [r, mul_pow]
  simp_rw [hf]
  exact (mul_eq_zero.mp ((geom_sum_mul r k).trans (sub_eq_zero.mpr heq))).resolve_right
    (sub_ne_zero.mpr hne)

private theorem mon_scale (a b c d n : ℕ) (k i : ℕ) (z : V) :
    phase k n i * oneMon a b c d (root k ^ i • z) =
    ((root k ^ i)^(a+b) * conj ((root k ^ i)^(n+c+d))) * oneMon a b c d z := by
  simp only [phase,oneMon,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,mul_pow,pow_add,map_pow]
  ac_rfl

private theorem average_mon (a b c d e k g h n m : ℕ) :
    average n m (mon a b c d e k g h) =
    (((∑ i ∈ Finset.range m, (root m ^ i)^(a+b) * conj ((root m ^ i)^(n+c+d))) *
      (∑ j ∈ Finset.range m, (root m ^ j)^(e+k) * conj ((root m ^ j)^(n+g+h)))) /
      ((m:ℂ)*m)) • mon a b c d e k g h := by
  funext z
  rw [average, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mon]
  rw [mul_mul_mul_comm (phase m n i), mon_scale, mon_scale]
  ac_rfl

private theorem average_eventually (n : ℕ) {u : F} (hu : u ∈ bank) :
    ∀ᶠ k in atTop, average n k u ∈ Submodule.span ℂ (wtMon n) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,c,d,e,k,g,h,rfl⟩ := hx
    filter_upwards [eventually_gt_atTop (a+b),eventually_gt_atTop (n+c+d),
      eventually_gt_atTop (e+k),eventually_gt_atTop (n+g+h)] with m h₁ h₂ h₃ h₄
    rw [average_mon]
    by_cases hz : a+b = n+c+d
    · by_cases hw : e+k = n+g+h
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨a,b,c,d,e,k,g,h,hz,hw,rfl⟩)
      rw [root_sum_vanish h₃ h₄ hw]; simp
    rw [root_sum_vanish h₁ h₂ hz]; simp
  | zero =>
    exact Eventually.of_forall fun k => by
      rw [show average n k 0 = 0 by funext z; simp [average]]
      exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with k hk hl
    have he : average n k (x+y) = average n k x + average n k y := by
      funext z
      simp only [average, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
    rw [he]
    exact Submodule.add_mem _ hk hl
  | smul r x _ hx =>
    filter_upwards [hx] with k hk
    have he : average n k (r • x) = r • average n k x := by
      funext z
      simp only [average, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum,
        mul_left_comm r]
    rw [he]
    exact Submodule.smul_mem _ r hk

private theorem average_fixes {n k : ℕ} (hk : 0 < k) {u : F} (hu : Equiv n u)
    {z : X} (hz : z ∈ U) : average n k u z = u z := by
  have he (i j : ℕ) :
      phase k n i * phase k n j * u (root k ^ i • z.1, root k ^ j • z.2) = u z := by
    rw [hu _ _ (root_unit hk i) (root_unit hk j) z hz, ← mul_assoc, mul_mul_mul_comm,
      phase_cancel hk, phase_cancel hk, one_mul, one_mul]
  have h : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [average,div_eq_iff (mul_ne_zero h h)]
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

private theorem average_bound {n k : ℕ} (hk : 0 < k) {f : F} {ε : ℝ}
    (h : ∀ z ∈ U, ‖f z‖ ≤ ε) {z : X} (hz : z ∈ U) : ‖average n k f z‖ ≤ ε := by
  have he (i j : ℕ) :
      ‖phase k n i * phase k n j * f (root k ^ i • z.1, root k ^ j • z.2)‖ ≤ ε := by
    rw [norm_mul, norm_mul, phase_unit hk, phase_unit hk, one_mul, one_mul]
    apply h
    simpa only [U, Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,norm_smul,
      root_unit hk,one_mul] using hz
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [average,norm_div,norm_mul,Complex.norm_natCast,div_le_iff₀ (mul_pos hk' hk')]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range k, ∑ _j ∈ Finset.range k, ε :=
      Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => he i j))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

/-- Uniform density for functions transforming by the character (a b)^n. -/
theorem mon_dense {n : ℕ} {u : F} (hc : ContinuousOn u U) (hu : Equiv n u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ Submodule.span ℂ {f : F | ∃ a b c d e k g h : ℕ,
      a+b = n+c+d ∧ e+k = n+g+h ∧ f = mon a b c d e k g h},
      ∀ z ∈ U, ‖u z-p z‖ ≤ ε := by
  obtain ⟨q,hq,hd⟩ := bank_dense compact_U hc he
  obtain ⟨k,hk,hmem⟩ := ((eventually_gt_atTop 0).and (average_eventually n hq)).exists
  refine ⟨average n k q,hmem,fun z hz => ?_⟩
  have hsub : average n k (u-q) z = average n k u z - average n k q z := by
    simp only [average, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div]
  rw [← average_fixes hk hu hz, ← hsub]
  exact average_bound hk hd hz

end Lee.Phase.Wt

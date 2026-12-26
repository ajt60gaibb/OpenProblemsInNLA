import Lee.BiRoot
import Mathlib.Topology.Separation.Connected
import Mathlib.Algebra.Polynomial.Roots

/-!
Symmetry of the normalized root and of a polynomial approximant. The ratio of
two roots is continuous, and takes values in a finite set on a connected set.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Matrix
open scoped Matrix ComplexConjugate

variable {H N : ℕ}

private theorem preconnected_closedBi (H : ℕ) : IsPreconnected (ClosedBi H) := by
  have he : ClosedBi H = (Metric.closedBall (0 : ℂ) (R H)) ×ˢ
      (Metric.closedBall (0 : ℂ) (R H)) := by
    ext z
    simp [ClosedBi, Metric.mem_closedBall]
  rw [he]
  exact ((convex_closedBall _ _).prod (convex_closedBall _ _)).isPreconnected

private theorem torus_adjoint_bi (G : Coeff N) (x y : ℂ) :
    torus Gᴴ x y = conj (torus G (conj y) (conj x)) := by
  unfold torus
  simp only [map_sum, map_mul, map_pow, Complex.conj_conj, conjTranspose_apply, Complex.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem torus_average_bi (G : Coeff N) (x y : ℂ) :
    torus ((1/2 : ℂ) • (G + Gᴴ)) x y = (1/2 : ℂ) * (torus G x y + torus Gᴴ x y) := by
  unfold torus
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (1/2 : ℂ) * (G i j + Gᴴ i j) * x ^ (i:ℕ) * y ^ (j:ℕ) = _
  ring

theorem bi_conj (hN : 0 < N) (J : Coeff N) (hj : J.IsHermitian) (f : ℂ × ℂ → ℂ)
    (hf : ContinuousOn f (ClosedBi H)) (hf0 : f (0,0) = 1)
    (he : ∀ z ∈ ClosedBi H, f z ^ N = torus J z.1 z.2 ^ (deg H - k H))
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus J x y ≠ 0) :
    ∀ z ∈ ClosedBi H, conj (f (conj z.2, conj z.1)) = f z := by
  let c : ℂ × ℂ → ℂ × ℂ := fun z => (conj z.2, conj z.1)
  have hc : Continuous c := by unfold c; fun_prop
  have hm : Set.MapsTo c (ClosedBi H) (ClosedBi H) := by
    intro z hz
    exact ⟨by simpa [c] using hz.2, by simpa [c] using hz.1⟩
  let g : ℂ × ℂ → ℂ := (conj ∘ f ∘ c) / f
  have hfn (z : ℂ × ℂ) (hz : z ∈ ClosedBi H) : f z ≠ 0 := by
    intro h
    have hu := he z hz
    rw [h, zero_pow hN.ne'] at hu
    exact (pow_ne_zero _ (hne _ _ hz.1 hz.2)) hu.symm
  have hg : ContinuousOn g (ClosedBi H) :=
    (Complex.continuous_conj.comp_continuousOn (hf.comp hc.continuousOn hm)).div hf hfn
  have hu : (g '' ClosedBi H).Finite := by
    apply (Polynomial.nthRootsFinset N (1:ℂ)).finite_toSet.subset
    rintro _ ⟨z,hz,rfl⟩
    apply (Polynomial.mem_nthRootsFinset hN (1:ℂ)).mpr
    change (conj (f (c z)) / f z) ^ N = 1
    rw [div_pow, ← map_pow, he _ (hm hz), map_pow]
    have hid : conj (torus J (c z).1 (c z).2) = torus J z.1 z.2 :=
      (torus_adjoint_bi J z.1 z.2).symm.trans (by rw [hj.eq])
    rw [hid, ← he _ hz, div_self (pow_ne_zero _ (hfn _ hz))]
  have hs : (g '' ClosedBi H).Subsingleton :=
    Set.not_nontrivial_iff.mp (fun h => ((preconnected_closedBi H).image g hg).infinite_of_nontrivial h hu)
  have h0 : (0,0) ∈ ClosedBi H := by
    have hr : 0 ≤ R H := by unfold R pad; positivity
    simp [ClosedBi,hr]
  intro z hz
  have heq : g z = 1 := by
    rw [hs (Set.mem_image_of_mem g hz) (Set.mem_image_of_mem g h0)]
    simp [g,c,hf0]
  exact (div_eq_one_iff_eq (hfn z hz)).mp heq

theorem bi_symm (hN : 0 < N) (J : Coeff N) (hj : J.IsHermitian) (f : ℂ × ℂ → ℂ)
    (hf : ContinuousOn f (ClosedBi H)) (hf0 : f (0,0) = 1)
    (he : ∀ z ∈ ClosedBi H, f z ^ N = torus J z.1 z.2 ^ (deg H - k H))
    (G : Coeff (deg H))
    (hG : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖torus G x y - f (x,y)‖ < ‖f (x,y)‖)
    (hne : ∀ x y : ℂ, ‖x‖ ≤ R H → ‖y‖ ≤ R H → torus J x y ≠ 0) :
    ∃ K : Coeff (deg H), K.IsHermitian ∧
      ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖torus K x y - f (x,y)‖ < ‖f (x,y)‖ := by
  refine ⟨(1/2 : ℂ) • (G + Gᴴ), ?_, ?_⟩
  · have hh : (G + Gᴴ).IsHermitian := by
      rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm Gᴴ G]
    exact hh.smul (by simp [IsSelfAdjoint])
  intro x y hx hy
  have hr : 1 ≤ R H := by unfold R pad; exact le_add_of_nonneg_right (by positivity)
  have hz : (x,y) ∈ ClosedBi H := ⟨hx.le.trans hr,hy.le.trans hr⟩
  have hs : conj (f (conj y,conj x)) = f (x,y) := bi_conj hN J hj f hf hf0 he hne _ hz
  have hb : ‖torus Gᴴ x y - f (x,y)‖ < ‖f (x,y)‖ := by
    rw [torus_adjoint_bi, ← hs, ← map_sub, Complex.norm_conj, Complex.norm_conj]
    exact hG _ _ (by simpa using hy) (by simpa using hx)
  rw [torus_average_bi,
    show (1/2 : ℂ) * (torus G x y + torus Gᴴ x y) - f (x,y) =
      (1/2 : ℂ) * ((torus G x y - f (x,y)) + (torus Gᴴ x y - f (x,y))) by ring,
    norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
  linarith [hG x y hx hy]

end Lee.Phase

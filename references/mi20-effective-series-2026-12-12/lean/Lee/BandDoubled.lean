import Lee.BandRotate

/-! Transport of the single-matrix localization bound to the linearized pair. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Cert
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder

/-- The factor 32 accounts for the two copies of the scale, the dilation by
two and the original single-matrix constant. -/
theorem band_blocks {n l : ℕ} {Q Z : Matrix (Fin n) (Fin n) ℂ} {p ε : ℝ}
    {φ : Fin l → Fin n → ℝ} {t : Fin n → ℝ} (_hp : 1 < p) (hp' : p < 2)
    (he : 0 ≤ ε) (ht : ∀ i, 0 ≤ t i) (h1 : Q ≤ diagonal (fun i => (t i:ℂ)))
    (h2 : -Q ≤ diagonal (fun i => (t i:ℂ))) (h3 : Z ≤ diagonal (fun i => (t i:ℂ)))
    (hz : Z.PosSemidef) (hq : Q.IsHermitian) (hφ : ∀ i b, 0 ≤ φ i b)
    (hφ2 : ∀ b, ∑ i, φ i b ^ 2 = 1)
    (hd : ∀ b c, 0 < t c → t c ≤ t b → (1-∑ i, φ i b * φ i c)^2 * t c ≤ ε^2 * t b)
    (hneg : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
      {g : ι → ℝ} {ψ : Fin l → ι → ℝ}, (∀ i, 0 ≤ g i) →
      B ≤ diagonal (fun i => (g i:ℂ)) → -B ≤ diagonal (fun i => (g i:ℂ)) →
      B.IsHermitian → (∀ i b, 0 ≤ ψ i b) → (∀ b, ∑ i, ψ i b ^ 2 = 1) →
      (∀ b c, 0 < g c → g c ≤ g b → (1-∑ i, ψ i b * ψ i c)^2 * g c ≤ ε^2 * g b) →
      let W := fun i => diagonal fun b => ((ψ i b ^ (1 / p) : ℝ) : ℂ)
      |negTrace p B - ∑ i, negTrace p (W i * B * W i)| ≤ 4 * ε * (∑ i, g i ^ p)) :
    let W := fun i => diagonal fun b => ((φ i b ^ (1 / p) : ℝ) : ℂ)
    |negTrace p (linearize Q Z) - ∑ i, negTrace p (linearize (W i * Q * W i)
      (W i * Z * W i))| ≤ 32 * ε * (∑ i, t i ^ p) := by
  intro W
  let k := Sum.elim (id : Fin n → Fin n) (id : Fin n → Fin n)
  let g := fun j => 2 * t (k j)
  let ψ := fun i j => φ i (k j)
  let V := fun i => diagonal fun j => ((ψ i j ^ (1 / p) : ℝ) : ℂ)
  have hg (j) : 0 ≤ g j := mul_nonneg (by norm_num) (ht _)
  have ht' : diagonal (fun i => (g i : ℂ)) =
      diagonal (fun i => (2:ℂ) * ((Sum.elim t t i : ℝ) : ℂ)) := by
    congr 1
    funext j
    cases j <;> simp [g, k]
  obtain ⟨hl,hr⟩ := linearize_order h1 h2 h3 hz
  rw [← ht'] at hl hr
  have hd' (b c) (hc : 0 < g c) (hbc : g c ≤ g b) :
      (1-∑ i, ψ i b * ψ i c)^2 * g c ≤ ε^2 * g b := by
    unfold g at hc hbc ⊢
    unfold ψ
    linarith only [hd (k b) (k c) (by linarith only [hc]) (by linarith only [hbc])]
  have hh : |negTrace p (linearize Q Z) - ∑ i, negTrace p (V i * linearize Q Z * V i)| ≤
      4 * ε * (∑ i, g i ^ p) :=
    hneg (ψ := ψ) hg hl hr (hermitian hq Z) (fun i j => hφ i (k j))
      (fun j => hφ2 (k j)) hd'
  have heq (i) : V i * linearize Q Z * V i =
      linearize (W i * Q * W i) (W i * Z * W i) := by
    have hu : (W i)ᴴ = W i := by
      unfold W
      rw [diagonal_conjTranspose]
      simp [Pi.star_def]
    have hv : V i = fromBlocks (W i) 0 0 (W i) := by
      unfold W
      rw [fromBlocks_diagonal]
      unfold V
      congr 1
      funext j
      cases j <;> rfl
    simp [hv, linearize, fromBlocks_multiply, hu, Matrix.mul_assoc]
  simp only [heq] at hh
  have hpow : (2:ℝ)^p ≤ 4 := by
    apply (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hp'.le).trans
    norm_num
  have hs : ∑ i, g i ^ p ≤ 8 * ∑ i, t i ^ p := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change (2 * t i)^p + (2 * t i)^p ≤ 8 * t i ^ p
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (ht i)]
    linarith only [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (ht i) p)]
  refine hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_)
  ring

end Lee.Cert

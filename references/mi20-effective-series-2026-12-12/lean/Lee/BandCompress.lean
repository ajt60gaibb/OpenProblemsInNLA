import Lee.Localize
import Lee.RowFidelity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
Compression onto the nonzero part of a coordinate band. The two
rectangular products have equal traces for functions vanishing at zero.
This also handles the doubled matrix and the empty band.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace Lee.Cert
open Matrix Lee.Block NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem band_op_le {A : Matrix ι ι ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hA : A.IsHermitian) (h1 : A ≤ algebraMap ℝ _ d) (h2 : -A ≤ algebraMap ℝ _ d) :
    ‖A‖ ≤ d := by
  obtain h | h := subsingleton_or_nontrivial (Matrix ι ι ℂ)
  · simpa [Subsingleton.elim A 0] using hd
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum A hA.isSelfAdjoint with hi|hi
  · exact (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mp h1 _ hi
  · have hlo : algebraMap ℝ _ (-d) ≤ A := by rw [map_neg, neg_le]; exact h2
    exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mp hlo _ hi)

private theorem band_col_zero {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    {i : ι} (hi : A i i = 0) : ∀ j, A j i = 0 := by
  let v : ι → ℂ := Pi.single i 1
  have hh : star v ⬝ᵥ A *ᵥ v = 0 := by
    simp [v, Matrix.mulVec_single, hi]
  have h := ha.dotProduct_mulVec_zero_iff.mp hh
  intro j
  simpa [v, Matrix.mulVec_single] using congrFun h j

private theorem band_zero_of_le {A : Matrix ι ι ℂ} {t : ι → ℝ}
    (h1 : A ≤ diagonal (fun i => (t i:ℂ))) (h2 : -A ≤ diagonal (fun i => (t i:ℂ)))
    {i : ι} (hi : t i = 0) : ∀ j, A j i = 0 := by
  have hu := Matrix.le_iff.mp h1
  have hl := Matrix.le_iff.mp h2
  have h₀ : A i i = 0 := by
    apply le_antisymm
    · simpa [hi] using hu.diag_nonneg (i:=i)
    · simpa [hi] using hl.diag_nonneg (i:=i)
  have he := band_col_zero hu (i:=i) (by simp [hi,h₀])
  intro j
  by_cases hh : j = i
  · rwa [hh]
  · simpa [Matrix.diagonal_apply,hh] using he j

private def inclBand (s : Finset ι) : Matrix ι (Fin s.card) ℂ :=
  Matrix.of fun i j => if (s.equivFin.symm j).val = i then 1 else 0

private theorem inclBand_iso (s : Finset ι) : (inclBand s)ᴴ * inclBand s = 1 := by
  ext i j
  have hinj : Function.Injective (fun i => (s.equivFin.symm i).val) :=
    Subtype.val_injective.comp s.equivFin.symm.injective
  simp [inclBand, Matrix.mul_apply, Matrix.one_apply, eq_comm, hinj.eq_iff]

private theorem inclBand_mul (s : Finset ι) {A : Matrix ι ι ℂ}
    (hA : ∀ i, i ∉ s → ∀ j, A j i = 0) : A * inclBand s * (inclBand s)ᴴ = A := by
  have h (i : ι) (j : Fin s.card) :
      (A * inclBand s) i j = A i (s.equivFin.symm j).val := by
    simp [inclBand, Matrix.mul_apply]
  ext i j
  rw [Matrix.mul_apply]
  simp only [h]
  simp only [inclBand, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star,
    star_one, star_zero, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ s
  · let k := s.equivFin ⟨j,hj⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro l _ hl
      rw [ite_eq_right]
      intro he
      apply hl
      apply s.equivFin.symm.injective
      apply Subtype.ext
      simpa [k] using he
    · simp
  · rw [hA j hj i]
    apply Finset.sum_eq_zero
    intro l _
    rw [ite_eq_right]
    intro he
    exact hj (he ▸ (s.equivFin.symm l).property)

private theorem band_spectral {U : Matrix ι κ ℂ} {A : Matrix ι ι ℂ}
    (h : A * U * Uᴴ = A) (f : ℝ → ℝ) (hf : f 0 = 0) :
    spectralSum f (Uᴴ * A * U) = spectralSum f A := by
  rw [Matrix.mul_assoc, Neutral.spectralSum_mul_comm f hf, h]

private theorem band_linearize {U : Matrix ι κ ℂ} {Q Z : Matrix ι ι ℂ}
    (hz : Z.IsHermitian) (hq : Q * U * Uᴴ = Q) (hz' : Z * U * Uᴴ = Z)
    {p : ℝ} (hp : 0 < p) :
    negTrace p (linearize (Uᴴ * Q * U) (Uᴴ * Z * U)) = negTrace p (linearize Q Z) := by
  let V := fromBlocks U (0 : Matrix ι κ ℂ) 0 U
  have h₁ : linearize Q Z * V * Vᴴ = linearize Q Z := by
    simp [linearize, V, fromBlocks_conjTranspose, fromBlocks_multiply, hz.eq, hq, hz']
  have h₂ : Vᴴ * linearize Q Z * V = linearize (Uᴴ * Q * U) (Uᴴ * Z * U) := by
    simp [linearize, V, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_assoc]
  rw [← h₂]
  exact band_spectral h₁ (fun x => max (-x) 0 ^ p) (by simp [Real.zero_rpow hp.ne'])

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem band_compress_le {A B : Matrix ι ι ℂ} (h : A ≤ B)
    (U : Matrix ι κ ℂ) : Uᴴ * A * U ≤ Uᴴ * B * U := by
  have hh := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub, Matrix.sub_mul] at hh
  exact Matrix.le_iff.mpr hh

private theorem band_diag_le {t w : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (ht : ∀ i, 0 ≤ t i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : ∀ i, w i ≠ 0 → t i ≤ d) :
    let W := diagonal fun i => (w i:ℂ)
    W * diagonal (fun i => (t i:ℂ)) * W ≤ algebraMap ℝ _ d := by
  dsimp only
  rw [Matrix.le_iff, Matrix.algebraMap_eq_diagonal, diagonal_mul_diagonal,
    diagonal_mul_diagonal, diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (d:ℂ) - w i * t i * w i
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  refine Complex.nonneg_iff.mpr ⟨?_,rfl⟩
  rw [Complex.ofReal_re]
  rw [sub_nonneg]
  by_cases hi : w i = 0
  · simpa [hi] using hd.le
  · obtain ⟨hl,hu⟩ := hw i
    exact (mul_le_of_le_one_right (mul_nonneg hl (ht i)) hu).trans
      ((mul_le_of_le_one_left (ht i) hu).trans (hs _ hi))

private theorem band_bound {t w : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (ht : ∀ i, 0 ≤ t i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : ∀ i, w i ≠ 0 → t i ≤ d)
    {A : Matrix ι ι ℂ} (h : A ≤ diagonal (fun i => (t i:ℂ)))
    {U : Matrix ι κ ℂ} (hu : Uᴴ * U = 1) :
    let W := diagonal fun i => (w i:ℂ)
    Uᴴ * (W * A * W) * U ≤ algebraMap ℝ _ d := by
  let W := diagonal fun i => (w i:ℂ)
  have he : Wᴴ = W := by simp [W, diagonal_conjTranspose]
  have hl := band_compress_le h W
  rw [he] at hl
  have hu' := band_compress_le (hl.trans (band_diag_le hd ht hw hs)) U
  simpa only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hu] using hu'

private theorem band_support {A : Matrix ι ι ℂ} {t φ : ι → ℝ} {p : ℝ}
    (hp : 0 < p) (ht : ∀ i, 0 ≤ t i)
    (h1 : A ≤ diagonal (fun i => (t i:ℂ))) (h2 : -A ≤ diagonal (fun i => (t i:ℂ))) :
    let s := Finset.univ.filter (fun i => φ i ≠ 0 ∧ 0 < t i)
    let W := diagonal fun i => ((φ i ^ (1 / p) : ℝ):ℂ)
    (W*A*W) * inclBand s * (inclBand s)ᴴ = W*A*W := by
  apply inclBand_mul
  intro i hi j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_cases hz : φ i = 0
  · simp [Matrix.mul_diagonal, hz, Real.zero_rpow (inv_pos.mpr hp).ne']
  have ht0 : t i = 0 := (le_of_not_gt (fun h => hi ⟨hz,h⟩)).antisymm (ht i)
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, band_zero_of_le h1 h2 ht0 j]

theorem compress_pos_trace {n : ℕ} {p : ℝ} (hp : 0 < p)
    {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.PosSemidef) :
    schattenNorm p A ^ p = posTrace p A := by
  have hn : 0 ≤ ∑ i, ha.isHermitian.eigenvalues i ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha.eigenvalues_nonneg i) _
  rw [posTrace, spectralSum_eq _ ha.isHermitian, Internal.schattenNorm_posSemidef ha,
      one_div, Real.rpow_inv_rpow hn hp.ne']
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (ha.eigenvalues_nonneg i)]

/-- A window can be compressed to the coordinates with strictly positive
scale and nonzero weight. Its operator radius and all three traces survive. -/
theorem compress_band {p : ℝ} (hp : 1 < p) (m : ℕ) (x : Input) (t φ : Fin x.n → ℝ)
    (d : ℝ) (hd : 0 < d) (ht : ∀ i, 0 ≤ t i) (hφ : ∀ i, 0 ≤ φ i ∧ φ i ≤ 1)
    (hs : ∀ i, φ i ≠ 0 → t i ≤ d)
    (h1 : x.Q ≤ diagonal (fun i => (t i:ℂ))) (h2 : -x.Q ≤ diagonal (fun i => (t i:ℂ)))
    (h3 : x.Z ≤ diagonal (fun i => (t i:ℂ))) :
    let W := diagonal fun i => ((φ i ^ (1 / p) : ℝ):ℂ)
    ∃ y : Input, y.radius d ∧ y.n = (Finset.univ.filter (fun i => φ i ≠ 0 ∧ 0 < t i)).card ∧
      y.triple m p = ⟨posTrace p (W*x.Z*W), negTrace p (linearize (W*x.Q*W) (W*x.Z*W)),
        ((m:ℝ)-1) ^ (1-p) * posTrace p (W*x.Q*W) - negTrace p (W*x.Q*W)⟩ := by
  let s := Finset.univ.filter (fun i => φ i ≠ 0 ∧ 0 < t i)
  let U := inclBand s
  have hu : Uᴴ * U = 1 := inclBand_iso s
  let w := fun i => φ i ^ (1 / p)
  let W := diagonal fun i => (w i:ℂ)
  have he : Wᴴ = W := by simp [W, diagonal_conjTranspose]
  let Q := W * x.Q * W
  let Z := W * x.Z * W
  have hQ : Q.IsHermitian := by
    simp [Q, Matrix.IsHermitian, he, x.hQ.eq, Matrix.mul_assoc]
  have hZ : Z.PosSemidef := by
    simpa only [he] using x.hZ.conjTranspose_mul_mul_same W
  have hUQ : (Uᴴ * Q * U).IsHermitian := by
    simp [Matrix.IsHermitian, hQ.eq, Matrix.mul_assoc]
  have hUZ := hZ.conjTranspose_mul_mul_same U
  have hp0 := zero_lt_one.trans hp
  have hw (i) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨Real.rpow_nonneg (hφ i).1 _, Real.rpow_le_one (hφ i).1 (hφ i).2 (one_div_pos.mpr hp0).le⟩
  have hw' (i) (hi : w i ≠ 0) : t i ≤ d := by
    refine hs i fun hz => hi ?_
    unfold w
    rw [hz, Real.zero_rpow (one_div_pos.mpr hp0).ne']
  have h4 : -x.Z ≤ diagonal (fun i => (t i:ℂ)) :=
    (neg_nonpos.mpr x.hZ.nonneg).trans (x.hZ.nonneg.trans h3)
  have hq : Q * U * Uᴴ = Q := band_support (φ:=φ) hp0 ht h1 h2
  have hz : Z * U * Uᴴ = Z := band_support (φ:=φ) hp0 ht h3 h4
  refine ⟨⟨s.card, Uᴴ * Q * U, Uᴴ * Z * U, hUQ, hUZ⟩, ⟨hd, ?_, ?_⟩, rfl, ?_⟩
  · apply band_op_le hd.le hUQ (band_bound hd ht hw hw' h1 hu)
    simpa only [Matrix.mul_neg, Matrix.neg_mul] using band_bound hd ht hw hw' h2 hu
  · exact (CStarAlgebra.norm_le_iff_le_algebraMap _ hd.le hUZ.nonneg).mpr
      (band_bound hd ht hw hw' h3 hu)
  · have hf : (fun a : ℝ => max a 0 ^ p) 0 = 0 := by simp [Real.zero_rpow hp0.ne']
    have hg : (fun a : ℝ => max (-a) 0 ^ p) 0 = 0 := by simp [Real.zero_rpow hp0.ne']
    have ha : schattenNorm p (Uᴴ * Z * U) ^ p = posTrace p Z :=
      (compress_pos_trace hp0 hUZ).trans (band_spectral hz _ hf)
    have hb := band_linearize hZ.isHermitian hq hz hp0
    have hc : posTrace p (Uᴴ * Q * U) = posTrace p Q := band_spectral hq _ hf
    have hd' : negTrace p (Uᴴ * Q * U) = negTrace p Q := band_spectral hq _ hg
    dsimp only [Input.triple]
    rw [ha,hb,hc,hd']

end Lee.Cert

import NLA.TR29.Target

/-! The finite lattice used in the character decomposition of products of W states. -/

noncomputable section

namespace NLA.TR29

open Matrix

/-- The exponent lattice has columns `2 e_j + δ`. -/
def latticeMatrix {k : ℕ} (δ : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  2 • (1 : Matrix (Fin k) (Fin k) ℤ) +
    replicateCol Unit (fun i => (δ i : ℤ)) * replicateRow Unit (fun _ : Fin k => (1 : ℤ))

/-- The image is a finite-index submodule of the integer exponent space. -/
def exponentLattice {k : ℕ} (δ : Fin k → ℕ) : Submodule ℤ (Fin k → ℤ) :=
  (latticeMatrix δ).toLin'.range

/-- The index of the lattice used for a degree vector `δ+2`. -/
def latticeCount {k : ℕ} (δ : Fin k → ℕ) : ℕ := 2 ^ (k - 1) * (2 + ∑ i, δ i)

private theorem latticeMatrix_apply {k : ℕ} (δ : Fin k → ℕ) (i j : Fin k) :
    latticeMatrix δ i j = (if i = j then 2 else 0) + δ i := by
  rw [latticeMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem lattice_coordinates {k : ℕ} (δ : Fin k → ℕ) (u : Fin k → ℤ) (i : Fin k) :
    ((latticeMatrix δ).toLin' u) i = 2 * u i + δ i * (∑ j, u j) := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, latticeMatrix_apply, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp [ite_mul]

/-- No nonzero element of the exponent lattice lies in the relevant coefficient box. -/
theorem box_avoidance {k : ℕ} (δ : Fin k → ℕ) (v : Fin k → ℤ)
    (hv : v ∈ exponentLattice δ) (hlo : ∀ i, -(δ i : ℤ) - 1 ≤ v i)
    (hhi : ∀ i, v i ≤ 1) : v = 0 := by
  classical
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv
  let s : ℤ := ∑ i, u i
  have hcoord (i : Fin k) : ((latticeMatrix δ).toLin' u) i = 2 * u i + δ i * s :=
    lattice_coordinates δ u i
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have hu : ∀ i, 0 ≤ u i := by
      intro i
      have hδ : 0 ≤ (δ i : ℤ) := by positivity
      have hp := mul_nonneg hδ (show 0 ≤ -s - 1 by omega)
      have hlo' := hlo i
      rw [hcoord] at hlo'
      nlinarith
    exact False.elim ((not_lt_of_ge (Finset.sum_nonneg fun i _ => hu i)) hs)
  · have hu : ∀ i, u i ≤ 0 := by
      intro i
      have hhi' := hhi i
      rw [hcoord, hs, mul_zero, add_zero] at hhi'
      omega
    have hu0 : ∀ i, u i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hu i)).mp hs i (Finset.mem_univ i)
    ext i
    simp [hcoord, hu0, hs]
  · have hu : ∀ i, u i ≤ 0 := by
      intro i
      have hδ : 0 ≤ (δ i : ℤ) := by positivity
      have hp := mul_nonneg hδ hs.le
      have hhi' := hhi i
      rw [hcoord] at hhi'
      omega
    exact False.elim ((not_lt_of_ge (Finset.sum_nonpos fun i _ => hu i)) hs)

private theorem lattice_det {k : ℕ} (hk : 0 < k) (δ : Fin k → ℕ) :
    (latticeMatrix δ).det = latticeCount δ := by
  classical
  let u : Fin k → ℚ := fun i => (δ i : ℚ) / 2
  let v : Fin k → ℚ := fun _ => 1
  have hmap : (Int.castRingHom ℚ).mapMatrix (latticeMatrix δ) =
      (2 : ℚ) • (1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    change ((latticeMatrix δ i j : ℤ) : ℚ) = _
    rw [latticeMatrix_apply, Int.cast_add, Int.cast_natCast]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h, u, v] <;> ring
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_natCast]
  change (Int.castRingHom ℚ) (latticeMatrix δ).det = (latticeCount δ : ℚ)
  rw [RingHom.map_det, hmap, Matrix.det_smul,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, v, u, one_mul, Fintype.card_fin, latticeCount,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_sum]
  rw [← Finset.sum_div]
  have hpow : (2 : ℚ) ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow]
  ring

/-- The exact number of points of the exponent quotient. -/
theorem lattice_card {k : ℕ} (hk : 0 < k) (δ : Fin k → ℕ) :
    Nat.card ((Fin k → ℤ) ⧸ exponentLattice δ) = latticeCount δ := by
  classical
  have hpos : 0 < latticeCount δ := by unfold latticeCount; positivity
  have hdet : (latticeMatrix δ).det ≠ 0 := by rw [lattice_det hk]; exact_mod_cast hpos.ne'
  let f := (latticeMatrix δ).toLin'
  have hfinj : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero hdet
  let e : (Fin k → ℤ) ≃ₗ[ℤ] exponentLattice δ := LinearEquiv.ofInjective f hfinj
  have he : (exponentLattice δ).subtype ∘ₗ (e.toAddEquiv : (Fin k → ℤ) →+ exponentLattice δ).toIntLinearMap = f := by
    ext x i
    rfl
  rw [← Submodule.natAbs_det_equiv _ e.toAddEquiv, he]
  simp [f, LinearMap.det_toLin', lattice_det hk]

end NLA.TR29

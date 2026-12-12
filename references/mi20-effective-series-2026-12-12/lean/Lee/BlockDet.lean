import NLA.MI20.Definitions
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Lee.Block

variable {ι : Type}

/-- Linearization of the quadratic matrix polynomial. -/
def linearize (Q Z : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks Q Z Zᴴ 0

theorem hermitian {Q : Matrix ι ι ℂ} (h : Q.IsHermitian) (Z : Matrix ι ι ℂ) :
    (linearize Q Z).IsHermitian :=
  isHermitian_fromBlocks_iff.mpr ⟨h, rfl, conjTranspose_conjTranspose Z, isHermitian_zero⟩

variable [Fintype ι] [DecidableEq ι]

private theorem det_block (Q Z : Matrix ι ι ℂ) {t : ℂ} (ht : t ≠ 0) :
    (t • 1 - linearize Q Z).det = (t^2 • 1 - t • Q - Z * Zᴴ).det := by
  let Iₜ := t • (1 : Matrix ι ι ℂ)
  have hn : Iₜ.det ≠ 0 := by
    simp [Iₜ, ht]
  have hblock : t • 1 - linearize Q Z = fromBlocks (Iₜ - Q) (-Z) (-Zᴴ) Iₜ := by
    change t • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - fromBlocks Q Z Zᴴ 0 = _
    rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [Iₜ, sub_eq_add_neg]
  have hm : (t • 1 - linearize Q Z) * fromBlocks Iₜ 0 Zᴴ 1 =
      fromBlocks (t^2 • 1 - t • Q - Z * Zᴴ) (-Z) 0 Iₜ := by
    rw [hblock, fromBlocks_multiply]
    simp [Iₜ, smul_smul, pow_two, sub_eq_add_neg]
  apply mul_right_cancel₀ hn
  have he := congrArg Matrix.det hm
  rwa [det_mul, det_fromBlocks_zero₁₂, det_one, mul_one, det_fromBlocks_zero₂₁] at he

theorem det_linearize (Q Z : Matrix ι ι ℂ) (t : ℂ) :
    (t • 1 - linearize Q Z).det = (t^2 • 1 - t • Q - Z * Zᴴ).det := by
  have h : Set.EqOn (fun s : ℂ => (s • 1 - linearize Q Z).det)
      (fun s : ℂ => (s^2 • 1 - s • Q - Z * Zᴴ).det) ({0}ᶜ : Set ℂ) :=
    fun _ hs => det_block Q Z hs
  exact h.closure (by fun_prop) (by fun_prop)
    (show t ∈ closure ({0}ᶜ : Set ℂ) by simp)

/-- The determinant identity needed from the real symmetric representation of a
ternary hyperbolic form. No commutation of X and Y is required. -/
def Represents (X Y Q T : Matrix ι ι ℂ) : Prop :=
  ∀ t a b : ℂ, (t • 1 - a • Q - b • T).det =
    (t • 1 - a • (X - Y) - b • (X * Y)).det

theorem Represents.factor {X Y Q T : Matrix ι ι ℂ} (h : Represents X Y Q T)
    {Z : Matrix ι ι ℂ} (hz : Z * Zᴴ = T) :
    (linearize Q Z).charpoly = X.charpoly * (-Y).charpoly := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul, eval_charpoly, eval_charpoly, eval_charpoly, ← det_mul]
  simp only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  rw [det_linearize, hz, ← one_smul ℂ T, h, one_smul]
  congr 1
  simp [sub_eq_add_neg, mul_add, add_mul,
    smul_smul, pow_two, add_assoc, add_comm, add_left_comm]

theorem Represents.left_charpoly {X Y Q T : Matrix ι ι ℂ} (h : Represents X Y Q T) :
    Q.charpoly = (X - Y).charpoly := by
  apply Polynomial.funext
  intro t
  rw [eval_charpoly, eval_charpoly]
  simpa only [one_smul, zero_smul, sub_zero, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal] using h t 1 0

theorem Represents.right_charpoly {X Y Q T : Matrix ι ι ℂ} (h : Represents X Y Q T) :
    T.charpoly = (X * Y).charpoly := by
  apply Polynomial.funext
  intro t
  rw [eval_charpoly, eval_charpoly]
  simpa only [one_smul, zero_smul, sub_zero, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal] using h t 0 1

theorem roots_charpoly_neg (A : Matrix ι ι ℂ) :
    (-A).charpoly.roots = A.charpoly.roots.map (fun x => -x) := by
  have hh : (-A).charpoly = Polynomial.C ((-1 : ℂ)^Fintype.card ι) *
      A.charpoly.comp (-Polynomial.X) := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X, eval_charpoly, eval_charpoly, ← det_neg]
    rw [map_neg, neg_sub, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  rw [hh, Polynomial.roots_C_mul _ (by simp), Polynomial.roots_comp_neg_X]

/-- Sum of a real function over a Hermitian spectrum, with multiplicities. -/
def spectralSum (f : ℝ → ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map (fun z => f z.re)).sum

theorem spectralSum_eq (f : ℝ → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectralSum f A = ∑ i, f (hA.eigenvalues i) := by
  rw [spectralSum, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem Represents.sum_split {X Y Q T : Matrix ι ι ℂ} (h : Represents X Y Q T)
    {Z : Matrix ι ι ℂ} (hz : Z * Zᴴ = T) (f : ℝ → ℝ) :
    spectralSum f (linearize Q Z) = spectralSum f X + spectralSum (fun t => f (-t)) Y := by
  unfold spectralSum
  rw [h.factor hz, Polynomial.roots_mul
      (mul_ne_zero (charpoly_monic X).ne_zero (charpoly_monic (-Y)).ne_zero),
    roots_charpoly_neg, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  simp

/-- Trace of the negative part raised to the exponent p. -/
def negTrace (p : ℝ) := spectralSum (ι := ι) fun x => max (-x) 0 ^ p

/-- Trace of the positive part raised to the exponent p. -/
def posTrace (p : ℝ) := spectralSum (ι := ι) fun x => max x 0 ^ p

theorem Represents.negTrace_eq {X Y Q T : Matrix ι ι ℂ} (h : Represents X Y Q T)
    {Z : Matrix ι ι ℂ} (hz : Z * Zᴴ = T)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) {p : ℝ} (hp : 0 < p) :
    negTrace p (linearize Q Z) = spectralSum (fun x => x ^ p) Y := by
  rw [negTrace, h.sum_split hz, spectralSum_eq _ hx.isHermitian,
    spectralSum_eq _ hy.isHermitian, spectralSum_eq _ hy.isHermitian]
  have hzero : (∑ i, max (-hx.isHermitian.eigenvalues i) 0 ^ p) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_right (neg_nonpos.mpr (hx.eigenvalues_nonneg i)), Real.zero_rpow hp.ne']
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_neg, max_eq_left (hy.eigenvalues_nonneg i)]

theorem sandwich_charpoly (X : Matrix ι ι ℂ) {Y : Matrix ι ι ℂ} (hy : Y.PosSemidef) :
    (CFC.sqrt Y * X * CFC.sqrt Y).charpoly = (X * Y).charpoly := by
  rw [mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, CFC.sqrt_mul_sqrt_self Y hy.nonneg]

theorem sandwich_psd {X : Matrix ι ι ℂ} (Y : Matrix ι ι ℂ) (hx : X.PosSemidef) :
    (CFC.sqrt Y * X * CFC.sqrt Y).PosSemidef := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  simpa only [hs.eq] using hx.mul_mul_conjTranspose_same (CFC.sqrt Y)

theorem Represents.right_psd {X Y Q T : Matrix ι ι ℂ} (h : Represents X Y Q T)
    (ht : T.IsHermitian) (hx : X.PosSemidef) (hy : Y.PosSemidef) : T.PosSemidef := by
  have hs := sandwich_psd Y hx
  rw [ht.posSemidef_iff_eigenvalues_nonneg,
    (ht.eigenvalues_eq_eigenvalues_iff hs.isHermitian).mpr
      (h.right_charpoly.trans (sandwich_charpoly X hy).symm)]
  exact hs.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hs

private theorem det_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).det = A.det := by
  rw [Unitary.conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul]

theorem Represents.normalize {X Y Q T : Matrix ι ι ℂ} (h : Represents X Y Q T)
    (hq : Q.IsHermitian) (ht : T.IsHermitian) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    ∃ B : Matrix ι ι ℂ, B.IsHermitian ∧ Represents X Y (X - Y) B := by
  let U := Unitary.conjStarAlgAut ℂ _ hq.eigenvectorUnitary
  let V := Unitary.conjStarAlgAut ℂ _ (hx.sub hy).eigenvectorUnitary
  let F := U.symm.trans V
  have hf : F Q = X - Y := by
    have hh := hq.spectral_theorem
    rw [(hq.eigenvalues_eq_eigenvalues_iff (hx.sub hy)).mpr h.left_charpoly] at hh
    change V (U.symm Q) = X - Y
    rw [hh]
    simpa only [show U = Unitary.conjStarAlgAut ℂ _ hq.eigenvectorUnitary from rfl,
      StarAlgEquiv.symm_apply_apply] using (hx.sub hy).spectral_theorem.symm
  have hg (A : Matrix ι ι ℂ) : (F A).det = A.det := by
    change (V (U.symm A)).det = A.det
    rw [show (V (U.symm A)).det = (U.symm A).det from det_unitary_conj _ _]
    exact (det_unitary_conj hq.eigenvectorUnitary (U.symm A)).symm.trans
      (congrArg Matrix.det (U.apply_symm_apply A))
  refine ⟨F T, ht.isSelfAdjoint.map F, ?_⟩
  intro t a b
  have hdet := (hg (t • 1 - a • Q - b • T)).trans (h t a b)
  simpa only [map_sub, map_smul, map_one, hf] using hdet

/-- The trace of the sandwich that occurs in the positive-pair problem. -/
def fidelityPower (p : ℝ) (X Y : Matrix ι ι ℂ) : ℝ :=
  spectralSum (fun x => x ^ (p / 2)) (CFC.sqrt Y * X * CFC.sqrt Y)

/-- Given a definite representation of the ternary determinant, the block pair
can be taken with the *same* prescribed difference. Both objective terms are preserved. -/
theorem Represents.to_block {X Y Q T : Matrix ι ι ℂ} (h : Represents X Y Q T)
    (hq : Q.IsHermitian) (ht : T.IsHermitian) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    ∃ Z : Matrix ι ι ℂ, Z.PosSemidef ∧
      (linearize (X - Y) Z).charpoly = X.charpoly * (-Y).charpoly ∧
      ∀ p : ℝ, 0 < p →
        spectralSum (fun x => x ^ (p / 2)) (Zᴴ * Z) = fidelityPower p X Y ∧
        negTrace p (linearize (X - Y) Z) = spectralSum (fun x => x ^ p) Y := by
  obtain ⟨B,hb,hb'⟩ := h.normalize hq ht hx.isHermitian hy.isHermitian
  have hbp := hb'.right_psd hb hx hy
  let Z := CFC.sqrt B
  have hz : Z.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have he : Z * Zᴴ = B := by
    rw [hz.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hbp.nonneg
  refine ⟨Z,hz,hb'.factor he, fun p hp => ⟨?_, hb'.negTrace_eq he hx hy hp⟩⟩
  unfold fidelityPower spectralSum
  rw [Matrix.charpoly_mul_comm, he, hb'.right_charpoly, sandwich_charpoly _ hy]

/-- Hyperbolicity in the scalar variable of a monic determinant pencil. -/
def Hyperbolic (A B : Matrix ι ι ℂ) : Prop :=
  ∀ (a b : ℝ) (z : ℂ), (z • 1 - (a : ℂ) • A - (b : ℂ) • B).det = 0 → z.im = 0

private theorem real_root_of_hermitian {A : Matrix ι ι ℂ} (ha : A.IsHermitian) {z : ℂ}
    (hz : (z • 1 - A).det = 0) : z.im = 0 := by
  have hm : z ∈ spectrum ℂ A := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    change A.charpoly.eval z = 0
    simpa only [eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using hz
  rw [ha.spectrum_eq_image_range] at hm
  obtain ⟨x, _, rfl⟩ := hm
  rfl

private theorem product_root_right {X Y : Matrix ι ι ℂ} (hx : X.IsHermitian)
    (hy : Y.PosSemidef) {z : ℂ} (hz : (z • 1 - X * Y).det = 0) : z.im = 0 := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  apply real_root_of_hermitian (Matrix.isHermitian_mul_mul_conjTranspose (CFC.sqrt Y) hx)
  rw [hs.eq]
  have hc := congrArg (Polynomial.eval z) (sandwich_charpoly X hy)
  simp only [eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hc
  exact hc.trans hz

private theorem product_root_left {X Y : Matrix ι ι ℂ} (hx : X.PosSemidef)
    (hy : Y.IsHermitian) {z : ℂ} (hz : (z • 1 - X * Y).det = 0) : z.im = 0 := by
  apply product_root_right hy hx
  have hc := congrArg (Polynomial.eval z) (Matrix.charpoly_mul_comm Y X)
  simp only [eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hc
  exact hc.trans hz

omit [Fintype ι] in
private theorem real_smul_I (r : ℝ) :
    ((r : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
  Matrix.isHermitian_one.smul (Complex.conj_ofReal r)

omit [Fintype ι] in
private theorem nonneg_smul_I {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hr)

/-- For a nonzero product coefficient b, complete the shifted product with r=a/b.
At least one of X-rI and Y+rI is positive semidefinite. -/
theorem hyperbolic_pair {X Y : Matrix ι ι ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) : Hyperbolic (X - Y) (X * Y) := by
  intro a b z hz
  by_cases hb : b = 0
  · subst b
    simp only [Complex.ofReal_zero, zero_smul, sub_zero] at hz
    exact real_root_of_hermitian
      ((hx.isHermitian.sub hy.isHermitian).smul (Complex.conj_ofReal a)) hz
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  let r := a / b
  let w := z / (b : ℂ) - (r : ℂ) * r
  have hr : (b : ℂ) * r = a := by
    rw [show (r : ℂ) = (a : ℂ) / b from Complex.ofReal_div a b]
    exact mul_div_cancel₀ _ hb'
  have he : z • 1 - (a : ℂ) • (X - Y) - (b : ℂ) • (X * Y) =
      (b : ℂ) • (w • 1 - (X - (r : ℂ) • 1) * (Y + (r : ℂ) • 1)) := by
    dsimp only [w]
    simp only [sub_smul, smul_sub, smul_add, sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, smul_smul, mul_div_cancel₀ _ hb', hr]
    abel
  rw [he, det_smul] at hz
  have hh := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb')
  have hw : w.im = 0 := by
    rcases le_total 0 r with h | h
    · exact product_root_right (hx.isHermitian.sub (real_smul_I r)) (hy.add (nonneg_smul_I h)) hh
    · have hpos : (X - (r : ℂ) • 1).PosSemidef := by
        simpa only [Complex.ofReal_neg, neg_smul, sub_eq_add_neg] using
          hx.add (nonneg_smul_I (neg_nonneg.mpr h))
      exact product_root_left hpos (hy.isHermitian.add (real_smul_I r)) hh
  have hz' : z = (w + (r : ℂ) * r) * (b : ℂ) := by
    rw [show w = z / (b : ℂ) - (r : ℂ) * r from rfl, sub_add_cancel, div_mul_cancel₀ _ hb']
  rw [hz']
  simp [Complex.mul_im, hw]

/-- A standalone proposition for the determinantal representation step. Only
the Hermitian conclusion of Helton–Vinnikov is needed here. -/
def DeterminantalRepresentation (κ : Type) [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ A B : Matrix κ κ ℂ, Hyperbolic A B →
    ∃ Q T : Matrix κ κ ℂ, Q.IsHermitian ∧ T.IsHermitian ∧
      ∀ z a b : ℂ, (z • 1 - a • Q - b • T).det = (z • 1 - a • A - b • B).det

open NLA.MI20

theorem schattenNorm_rpow_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm p Z ^ p = spectralSum (fun x => x ^ (p / 2)) (Zᴴ * Z) := by
  have hn := posSemidef_conjTranspose_mul_self Z
  have hsum : 0 ≤ ∑ i, singularValue Z i ^ p := by
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  rw [schattenNorm, one_div, Real.rpow_inv_rpow hsum hp.ne',
    spectralSum_eq _ hn.isHermitian]
  apply Finset.sum_congr rfl
  intro i _
  rw [singularValue, Real.sqrt_eq_rpow, show p/2 = 1/2 * p by ring,
    Real.rpow_mul (hn.eigenvalues_nonneg i)]

/-- The forward fixed-difference reduction from the block theorem in the
manuscript, explicitly conditional on a general determinantal representation
theorem. The representing Z works simultaneously for every positive exponent. -/
theorem forward_of_representation {n : ℕ} (rep : DeterminantalRepresentation (Fin n))
    {X Y : Matrix (Fin n) (Fin n) ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef ∧
      (linearize (X - Y) Z).charpoly = X.charpoly * (-Y).charpoly ∧
      ∀ p : ℝ, 0 < p →
        schattenNorm p Z ^ p = fidelityPower p X Y ∧
        negTrace p (linearize (X - Y) Z) = spectralSum (fun x => x ^ p) Y := by
  obtain ⟨Q,T,hq,ht,h⟩ := rep _ _ (hyperbolic_pair hx hy)
  obtain ⟨Z,hz,he,hp⟩ := Represents.to_block h hq ht hx hy
  exact ⟨Z,hz,he,fun p hpos =>
    ⟨(schattenNorm_rpow_eq Z hpos).trans (hp p hpos).1, (hp p hpos).2⟩⟩

end Lee.Block

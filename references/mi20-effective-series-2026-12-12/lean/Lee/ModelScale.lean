import Lee.Model
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
Positive scaling of a matrix pair multiplies its difference spectrum by
the scale and both objective traces by the p-th power of the scale.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ℝ}

private theorem charpoly_scale (Q : Matrix ι ι ℂ) (hx : 0 < x) :
    (x • Q).charpoly = Q.charpoly.scaleRoots (x : ℂ) := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h : x • Q = (x:ℂ) • Q := by ext i j; simp [Complex.real_smul]
  rw [h]
  apply Polynomial.funext
  intro t
  obtain ⟨r,rfl⟩ : ∃ r : ℂ, (x:ℂ) * r = t := ⟨t/x, mul_div_cancel₀ _ hx'⟩
  rw [Polynomial.scaleRoots_eval_mul, Matrix.charpoly_natDegree_eq_dim,
    Matrix.eval_charpoly, Matrix.eval_charpoly]
  simp only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← smul_smul,
    ← smul_sub, Matrix.det_smul]

theorem spec_scale (Q : Matrix ι ι ℂ) (hx : 0 < x) :
    spec (x • Q) = (spec Q).map (fun y => x * y) := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [spec, spec, charpoly_scale Q hx, Polynomial.roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hx')]
  simp [Multiset.map_map]

theorem pos_scale (Q : Matrix ι ι ℂ) (hx : 0 < x) :
    pos (x • Q) = (pos Q).map (fun y => x * y) := by
  rw [pos, spec_scale Q hx, Multiset.filter_map]
  simp [mul_pos_iff_of_pos_left hx, pos]

private theorem trace_scale (q : ℝ) {Q Z : Matrix ι ι ℂ} (hz : Z.PosSemidef)
    (h : Q.charpoly = Z.charpoly) (hx : 0 < x) :
    spectralSum (fun y => y ^ q) (x • Q) = x ^ q * spectralSum (fun y => y ^ q) Q := by
  have e (B : Matrix ι ι ℂ) :
      spectralSum (fun y => y ^ q) B = ((spec B).map (fun y => y ^ q)).sum := by
    simp [spec, spectralSum]
  rw [e, e, spec_scale Q hx, spec, h, hz.isHermitian.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  change ∑ i, (x * hz.isHermitian.eigenvalues i) ^ q = x ^ q * ∑ i, hz.isHermitian.eigenvalues i ^ q
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Real.mul_rpow hx.le (hz.eigenvalues_nonneg i)

private theorem fidelity_scale {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (p : ℝ) (hx : 0 < x) :
    fidelityPower p (x • X) (x • Y) = x ^ p * fidelityPower p X Y := by
  have hxy := trace_scale (p/2) (sandwich_psd Y hX)
    (sandwich_charpoly X hY).symm (mul_pos hx hx)
  rw [← sq, ← Real.rpow_natCast_mul hx.le] at hxy
  norm_num at hxy
  rw [sq, show 2 * (p / 2) = p by ring] at hxy
  unfold fidelityPower spectralSum
  rw [sandwich_charpoly _ (hY.smul hx.le), sandwich_charpoly _ hY, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  exact hxy

theorem Model.scale {p u v x : ℝ} {n : ℕ} {P N : Multiset ℝ}
    (h : Model p n P N u v) (_hp : 0 < p) (hx : 0 < x) :
    Model p n (P.map fun y => x*y) (N.map fun y => x*y) (x^p*u) (x^p*v) := by
  obtain ⟨k,hk,X,Y,hX,hY,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨k,hk,x • X,x • Y,hX.smul hx.le,hY.smul hx.le,?_,?_,
    fidelity_scale hX hY p hx,trace_scale p hY rfl hx⟩
  · rw [← smul_sub, pos_scale _ hx]
  · rw [← smul_sub, neg, neg, ← smul_neg, pos_scale _ hx]

end Lee.Pair

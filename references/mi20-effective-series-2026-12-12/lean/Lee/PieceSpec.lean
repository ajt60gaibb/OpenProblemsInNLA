import Lee.TaperDefs
import Lee.PieceBasic

/-!
The choice of the positive spectral subspace separates the two signs.
A vanishing scale removes the corresponding list of positive eigenvalues.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Taper
open Matrix Lee.Pair NLA.MI20 NLA.MI20.Internal
open scoped Matrix ComplexOrder MatrixOrder
variable {n : ℕ} {a b : ℝ}

private def ramp (a b x : ℝ) : ℝ := if 0 < x then a*x else b*x

private theorem ramp_filter (s : Multiset ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (s.map (ramp a b)).filter (0 < ·) = scaleList a (s.filter (0 < ·)) := by
  induction s using Multiset.induction_on with
  | empty => simp [scaleList]
  | cons x s ih =>
    rw [Multiset.map_cons]
    by_cases hx : 0 < x
    · rcases ha.eq_or_lt with he|hl
      · subst a
        simp [ramp, hx, scaleList] at ih ⊢
        exact ih
      rw [Multiset.filter_cons_of_pos _ (show 0 < ramp a b x by
        simpa [ramp, hx] using mul_pos hl hx), Multiset.filter_cons_of_pos _ hx, ih]
      simp [scaleList, hl.ne', ramp, hx]
    · have hnx : ¬ 0 < ramp a b x := by
        rw [ramp, ite_eq_right hx]
        exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hb (not_lt.mp hx))
      rw [Multiset.filter_cons_of_neg _ hnx, Multiset.filter_cons_of_neg _ hx, ih]

private theorem ramp_neg (s : Multiset ℝ) :
    (s.map (ramp a b)).map Neg.neg = (s.map Neg.neg).map (ramp b a) := by
  rw [Multiset.map_map, Multiset.map_map]
  apply congrArg (fun f => s.map f)
  funext x
  rcases lt_trichotomy 0 x with hx|hx|hx
  · simp [ramp, hx, hx.not_gt]
  · simp [← hx, ramp]
  · simp [ramp, hx, hx.not_gt]

private theorem spec_neg (Q : Matrix (Fin n) (Fin n) ℂ) :
    spec (-Q) = (spec Q).map Neg.neg := by
  simp [spec, Lee.Block.roots_charpoly_neg, Multiset.map_map]

private theorem spectral_image {Q : Matrix (Fin n) (Fin n) ℂ} (hq : Q.IsHermitian) (f : ℝ → ℝ) :
    spec (spectralFun hq (fun x => (f x : ℂ))) = (spec Q).map f := by
  unfold spec spectralFun
  rw [charpoly_unitary_conj, Matrix.charpoly_diagonal, Polynomial.roots_prod,
    hq.roots_charpoly_eq_eigenvalues]
  · simp [Function.comp_def]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private def indicator (x : ℝ) : ℝ := if 0 < x then 1 else 0

private def projector {Q : Matrix (Fin n) (Fin n) ℂ} (hq : Q.IsHermitian) :=
  spectralFun hq (fun x => (indicator x : ℂ))

private theorem projector_sq {Q : Matrix (Fin n) (Fin n) ℂ} (hq : Q.IsHermitian) :
    projector hq * projector hq = projector hq := by
  unfold projector
  rw [spectralFun_mul]
  apply congrArg (spectralFun hq)
  funext x
  by_cases hx : 0 < x <;> simp [indicator, hx]

private theorem mix_spectral {Q : Matrix (Fin n) (Fin n) ℂ} (hq : Q.IsHermitian) (a b : ℝ) :
    mix (projector hq) a b = spectralFun hq (fun x => if 0 < x then (a:ℂ) else (b:ℂ)) := by
  let U := (hq.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have he : (1 : Matrix (Fin n) (Fin n) ℂ) = U * (1 : Matrix (Fin n) (Fin n) ℂ) * star U := by
    rw [Matrix.mul_one]
    exact (Unitary.coe_mul_star_self hq.eigenvectorUnitary).symm
  unfold mix projector spectralFun
  rw [he, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j
    by_cases ht : 0 < hq.eigenvalues i <;> simp [ht, indicator, Complex.real_smul]
  · simp [h]

private theorem scaled_spectrum {X Y : Matrix (Fin n) (Fin n) ℂ} (hq : (X-Y).IsHermitian)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spec (piece (projector hq) a b X - piece (projector hq) a b Y) =
      (spec (X-Y)).map (ramp a b) := by
  have hc : cut (projector hq) a b * (X-Y) = (X-Y) * cut (projector hq) a b := by
    rw [cut, mix_spectral]
    conv_lhs => rhs; rw [← spectralFun_id hq]
    conv_rhs => lhs; rw [← spectralFun_id hq]
    rw [spectralFun_mul, spectralFun_mul]
    exact congrArg (spectralFun hq) (funext fun x => mul_comm _ _)
  rw [piece, piece, ← Matrix.sub_mul, ← Matrix.mul_sub, hc, Matrix.mul_assoc,
    cut_sq (projector_sq hq) ha hb, mix_spectral, ← spectral_image hq]
  apply congrArg spec
  conv_lhs => lhs; rw [← spectralFun_id hq]
  rw [spectralFun_mul]
  apply congrArg (spectralFun hq)
  funext x
  by_cases hx : 0 < x <;> simp [ramp, hx, mul_comm]

theorem split_projection (X Y : Matrix (Fin n) (Fin n) ℂ) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.IsHermitian ∧ P*P=P ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        pos (piece P a b X - piece P a b Y) = scaleList a (pos (X-Y)) ∧
        neg (piece P a b X - piece P a b Y) = scaleList b (neg (X-Y)) := by
  have hq := hx.isHermitian.sub hy.isHermitian
  refine ⟨projector hq, spectralFun_isHermitian_ofReal hq indicator, projector_sq hq, ?_⟩
  intro a b ha hb
  constructor
  · rw [pos, pos, scaled_spectrum hq ha hb, ramp_filter _ ha hb]
  · rw [Pair.neg, Pair.neg, pos, pos, spec_neg, spec_neg, scaled_spectrum hq ha hb, ramp_neg, ramp_filter _ hb ha]

end Lee.Taper

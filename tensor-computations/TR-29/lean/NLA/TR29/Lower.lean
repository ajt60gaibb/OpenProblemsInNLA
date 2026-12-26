import NLA.TR29.AntiPolynomial
import TR29.Count

/-! The chart features realize the full W lower bound. -/

noncomputable section

namespace NLA.TR29

/-- The first anti-diagonal of an added block is precisely its rational anti-moment. -/
private theorem pair_extra_same_anti {k r : ℕ} {d : Fin k → ℕ} {t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (ht : ∀ j l, t j + z l j ≠ 0) (i : Fin k)
    (s s' : ℕ) (hss : s + s' = d i + 1) (u v : Fin (2 ^ (k - 1))) :
    (∑ l, chartWeights d t w z l * extraFeature t z i s (otherEquiv i u) l *
      extraFeature t z i s' (otherEquiv i v) l) = antiMatrix d w z t i u v := by
  unfold extraFeature antiMatrix
  rw [pair_chart d t w z ht]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hactive : (z l i ^ (extraExponent i s (otherEquiv i u) i + extraExponent i s' (otherEquiv i v) i) *
      (t i + z l i) ^ ((d i : ℤ) - (if (i : Fin k) = i then (s : ℕ) else 1) -
        (if (i : Fin k) = i then (s' : ℕ) else 1))) = z l i ^ (d i + 1) / (t i + z l i) := by
    simp only [extraExponent, eq_self, dite_true, ite_true]
    have hs : (d i : ℤ) - (s : ℤ) - (s' : ℤ) = -1 := by omega
    rw [hss, hs, zpow_neg_one, div_eq_mul_inv]
  have hrest : (∏ j ∈ Finset.univ.erase i,
       z l j ^ (extraExponent i s (otherEquiv i u) j + extraExponent i s' (otherEquiv i v) j) *
        (t j + z l j) ^ ((d j : ℤ) - ((if j = i then s else 1 : ℕ) : ℤ) -
          ((if j = i then s' else 1 : ℕ) : ℤ))) =
      ∏ j ∈ Finset.univ.erase i, (otherPolynomial d t i (otherEquiv i u) (otherEquiv i v) j).eval (z l j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hpower : (d j : ℤ) - 1 - 1 = ((d j - 2 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub (hd j)]
      push_cast
      ring
    simp only [otherPolynomial, chartPoly_eval, extraExponent, dif_neg hji, if_neg hji, Nat.cast_one]
    rw [hpower, zpow_natCast]
  rw [hactive, hrest]
  simp only [antiNode, div_eq_mul_inv]
  ring

private theorem extra_det_ne_zero {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (hm : MomentRule d γ w z) (ht : ∀ j l, t j + z l j ≠ 0) (i : Fin k)
    (ha : (antiMatrix d w z t i).det ≠ 0) :
    (evaluationGram (chartWeights d t w z)
      (fun u : Fin (d i - 2) × Fin (2 ^ (k - 1)) =>
        extraFeature t z i (u.1.val + 2) (otherEquiv i u.2))).det ≠ 0 := by
  apply TR29.anti_diagonal_blocks (d i - 2) (2 ^ (k - 1)) (antiMatrix d w z t i) _ ha
  · intro s s' u v h
    exact pair_extra_same_zero hd hm ht i (s.val + 2) (s'.val + 2)
      (by omega) (by omega) (otherEquiv i u) (otherEquiv i v)
  · intro s s' u v h
    exact pair_extra_same_anti hd ht i (s.val + 2) (s'.val + 2)
      (by have := hd i; omega) u v

private def basicEquiv (k : ℕ) : Fin (2 ^ k) ≃ Bits k :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private def extraEquiv (k d : ℕ) : Fin ((d - 2) * 2 ^ (k - 1)) ≃
    Fin (d - 2) × Fin (2 ^ (k - 1)) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm

private def blockFeature {k r : ℕ} (d : Fin k → ℕ) (t : Fin k → ℂ) (z : Fin r → Fin k → ℂ) :
    (b : Fin (k + 1)) → Fin (TR29.wBlockSize k d b) → Fin r → ℂ := by
  apply Fin.cases
  · exact fun a => basicFeature t z (basicEquiv k a)
  · exact fun i a => extraFeature t z i ((extraEquiv k (d i) a).1.val + 2)
      (otherEquiv i (extraEquiv k (d i) a).2)

private theorem feature_orthogonal {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (hm : MomentRule d γ w z) (ht : ∀ j l, t j + z l j ≠ 0) :
    TR29.blocksOrthogonal (TR29.wBlockSize k d) (chartWeights d t w z) (blockFeature d t z) := by
  intro b c hbc a e
  refine Fin.cases ?_ (fun i => ?_) b c hbc a e
  · intro c hbc a e
    refine Fin.cases ?_ (fun j => ?_) c hbc e
    · simp
    · intro _ e
      change Fin (2 ^ k) at a
      let p := extraEquiv k (d j) e
      have hp := p.1.isLt
      change (∑ l, chartWeights d t w z l * basicFeature t z (basicEquiv k a) l *
        extraFeature t z j (p.1.val + 2) (otherEquiv j p.2) l) = 0
      calc
        _ = ∑ l, chartWeights d t w z l * extraFeature t z j (p.1.val + 2) (otherEquiv j p.2) l *
            basicFeature t z (basicEquiv k a) l :=
          Finset.sum_congr rfl (fun l _ => mul_right_comm _ _ _)
        _ = 0 := pair_extra_basic_zero hd hm ht j (p.1.val + 2) (by omega) (by omega)
          (otherEquiv j p.2) (basicEquiv k a)
  · intro c hbc a e
    let p := extraEquiv k (d i) a
    have hp := p.1.isLt
    refine Fin.cases ?_ (fun j => ?_) c hbc e
    · intro _ e
      exact pair_extra_basic_zero hd hm ht i (p.1.val + 2) (by omega) (by omega)
        (otherEquiv i p.2) (basicEquiv k e)
    · intro hij e
      let q := extraEquiv k (d j) e
      have hq := q.1.isLt
      exact pair_extra_extra_zero hd hm ht i j (fun h => hij (congrArg Fin.succ h))
        (p.1.val + 2) (q.1.val + 2) (by omega) (by omega) (by omega)
        (otherEquiv i p.2) (otherEquiv j q.2)

private theorem feature_diagonal {k r : ℕ} {d : Fin k → ℕ} {γ t : Fin k → ℂ}
    {w : Fin r → ℂ} {z : Fin r → Fin k → ℂ} (hd : ∀ j, 2 ≤ d j)
    (hm : MomentRule d γ w z) (hn : ∀ j, t j ≠ 0) (ht : ∀ j l, t j + z l j ≠ 0)
    (ha : ∀ j, (antiMatrix d w z t j).det ≠ 0) (b : Fin (k + 1)) :
    (TR29.weightedGram (chartWeights d t w z) (blockFeature d t z b)).det ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · change ((evaluationGram (chartWeights d t w z) (basicFeature t z)).submatrix
      (basicEquiv k) (basicEquiv k)).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self, basicGram_eq hd hm ht]
    exact productMatrix_det_ne_zero _ (fun i => localGram_det (hn i))
  · change ((evaluationGram (chartWeights d t w z)
      (fun u : Fin (d i - 2) × Fin (2 ^ (k - 1)) =>
        extraFeature t z i (u.1.val + 2) (otherEquiv i u.2))).submatrix
          (extraEquiv k (d i)) (extraEquiv k (d i))).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact extra_det_ne_zero hd hm ht i (ha i)

/-- Every exact fixed-block decomposition uses at least the claimed number of terms. -/
theorem rank_lower_exact {k r : ℕ} (hk : 0 < k) {d : Fin k → ℕ} (hd : ∀ j, 2 ≤ d j)
    (h : HasDecomposition d r) : termCount d ≤ r := by
  obtain ⟨γ, w, z, hm⟩ := h.toAffineMoments
  obtain ⟨t, hn, ht, ha⟩ := exists_admissible_chart hd hm
  exact TR29.tr29_gram_lower_bound k r hk d hd _ _ (feature_orthogonal hd hm ht)
    (feature_diagonal hd hm hn ht ha)

end NLA.TR29

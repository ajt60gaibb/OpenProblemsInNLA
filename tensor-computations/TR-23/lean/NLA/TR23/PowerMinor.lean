import NLA.TR23.AlgebraicCover
import NLA.TR23.RankBasics

namespace NLA.TR23

open scoped BigOperators

noncomputable section

variable {A B C : Type*}

def matrixPower (M : Matrix A B ℂ) (N : ℕ) : Matrix (Fin N → A) (Fin N → B) ℂ :=
  fun x y => ∏ i, M (x i) (y i)

theorem matrixPower_mul [Fintype B] (U : Matrix A B ℂ) (V : Matrix B C ℂ) (N : ℕ) :
    matrixPower (U * V) N = matrixPower U N * matrixPower V N := by
  ext i j
  simp only [matrixPower, Matrix.mul_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem matrixPower_one [DecidableEq A] (N : ℕ) :
    matrixPower (1 : Matrix A A ℂ) N = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [matrixPower]
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem matrixPower_rank_four {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M.det ≠ 0) (N : ℕ) :
    (matrixPower M N).rank = 4 ^ N := by
  have he : matrixPower M N * matrixPower M⁻¹ N = 1 := by
    rw [← matrixPower_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), matrixPower_one]
  have hm := Matrix.rank_of_det_ne_zero (Matrix.det_ne_zero_of_right_inverse he)
  simpa [Fintype.card_fun] using hm

def minorCol (c : Fin 3) (j : Fin 4) : Fin 3 × Fin 2 :=
  if hj : j.val < 3 then (⟨j.val,hj⟩,0) else (c,1)

def minorPair (r : Fin 126) (i : Fin 4) : Fin 3 × Fin 3 :=
  finProdFinEquiv.symm (_root_.TR23.Geometry.rows4 r i)

theorem flatIndex_0 (i : Fin 9) (j : Fin 3) (d : Fin 2) :
    flatIndex (_root_.TR23.Geometry.flatCoord 0 i j,d) =
      (j,((@finProdFinEquiv 3 3).symm i).1,((@finProdFinEquiv 3 3).symm i).2,d) := by
  decide +revert

theorem flatIndex_1 (i : Fin 9) (j : Fin 3) (d : Fin 2) :
    flatIndex (_root_.TR23.Geometry.flatCoord 1 i j,d) =
      (((@finProdFinEquiv 3 3).symm i).1,j,((@finProdFinEquiv 3 3).symm i).2,d) := by
  decide +revert

theorem flatIndex_2 (i : Fin 9) (j : Fin 3) (d : Fin 2) :
    flatIndex (_root_.TR23.Geometry.flatCoord 2 i j,d) =
      (((@finProdFinEquiv 3 3).symm i).1,((@finProdFinEquiv 3 3).symm i).2,j,d) := by
  decide +revert

def minor (T : Tensor) (r : MinorRow) := _root_.TR23.Geometry.appendedMinor (slice T 0) (slice T 1) r

private theorem minor_at (T : Tensor) (r : MinorRow) (u v : Fin 4) :
    minor T r u v = T (flatIndex
      (_root_.TR23.Geometry.flatCoord r.1 (_root_.TR23.Geometry.rows4 r.2.2 u)
        (minorCol r.2.1 v).1,(minorCol r.2.1 v).2)) := by
  by_cases h : v.val < 3 <;> simp [minor, _root_.TR23.Geometry.appendedMinor,
    _root_.TR23.Geometry.flatten, slice, minorCol, h]

/-- A power of the selected balanced four-by-four minor factors
through every rank decomposition of the corresponding tensor power. -/
theorem minorPower_rank_le {T : Tensor} {N rnk : ℕ} (h : HasRankLE (power T N) rnk)
    (r : MinorRow) : (matrixPower (minor T r) N).rank ≤ rnk := by
  rcases r with ⟨m,c,r⟩
  let p (i : Fin N → Fin 4) (j : Fin N) := (minorPair r (i j)).1
  let q (i : Fin N → Fin 4) (j : Fin N) := (minorPair r (i j)).2
  let t (i : Fin N → Fin 4) (j : Fin N) := (minorCol c (i j)).1
  let v (i : Fin N → Fin 4) (j : Fin N) := (minorCol c (i j)).2
  fin_cases m
  · let T' : Coefficients (Fin N → Fin 3) (Fin N → Fin 3) (Fin N → Fin 3) (Fin N → Fin 2) :=
      fun a => power T N (a.2.2.1,a.1,a.2.1,a.2.2.2)
    have h' : HasRankLE T' rnk := by
      obtain ⟨a,b,c,d,he⟩ := h
      refine ⟨b,c,a,d,fun x => (he _).trans (Finset.sum_congr rfl fun _ _ => ?_)⟩
      ring
    have he : matrixPower (minor T (0,c,r)) N = (fun i j => T' (p i,q i,t j,v j)) := by
      ext i j
      simp only [matrixPower, T', power, minor_at, flatIndex_0, minorPair, p,q,t,v]
    change (matrixPower (minor T (0,c,r)) N).rank ≤ _
    rw [he]
    exact rank_flatten_restrict h' p q t v
  · let T' : Coefficients (Fin N → Fin 3) (Fin N → Fin 3) (Fin N → Fin 3) (Fin N → Fin 2) :=
      fun a => power T N (a.1,a.2.2.1,a.2.1,a.2.2.2)
    have h' : HasRankLE T' rnk := by
      obtain ⟨a,b,c,d,he⟩ := h
      refine ⟨a,c,b,d,fun x => (he _).trans (Finset.sum_congr rfl fun _ _ => ?_)⟩
      ring
    have he : matrixPower (minor T (1,c,r)) N = (fun i j => T' (p i,q i,t j,v j)) := by
      ext i j
      simp only [matrixPower, T', power, minor_at, flatIndex_1, minorPair, p,q,t,v]
    change (matrixPower (minor T (1,c,r)) N).rank ≤ _
    rw [he]
    exact rank_flatten_restrict h' p q t v
  · have he : matrixPower (minor T (2,c,r)) N = (fun i j => power T N (p i,q i,t j,v j)) := by
      ext i j
      simp only [matrixPower, power, minor_at, flatIndex_2, minorPair, p,q,t,v]
    change (matrixPower (minor T (2,c,r)) N).rank ≤ _
    rw [he]
    exact rank_flatten_restrict h p q t v

theorem lower_rank_of_nonzero_minor {T : Tensor} {r : MinorRow}
    (hr : (minor T r).det ≠ 0) (N : ℕ) : 4 ^ N ≤ tensorRank (power T N) := by
  rw [← matrixPower_rank_four hr N]
  exact minorPower_rank_le (tensorRank_isLeast (power T N)).1 r

theorem sublevel_minorVanishing (T : Tensor) (hT : T ∈ sublevel cutoff) : minorVanishing T := by
  intro r
  by_contra! hr
  obtain ⟨s, hs, hsc⟩ := hT
  have hroot (m : ℕ) : 4 ≤ rootSequence T m := by
    have hr' : ((4 : ℝ) ^ (m+1 : ℕ)) ≤ (tensorRank (power T (m+1)) : ℝ) := by
      exact_mod_cast lower_rank_of_nonzero_minor hr (m+1)
    have hN : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hleft : ((4 : ℝ) ^ (m+1 : ℕ)) ^ ((1 : ℝ) / (m+1 : ℕ)) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
      rw [show ((m+1 : ℕ) : ℝ) * (1 / ((m+1 : ℕ) : ℝ)) = 1 by field_simp, Real.rpow_one]
    rw [← hleft]
    exact Real.rpow_le_rpow (by positivity) hr' (by positivity)
  have hfour : 4 ≤ s := le_of_tendsto_of_tendsto' tendsto_const_nhds hs hroot
  have hc : cutoff < 4 := by
    unfold cutoff
    calc
      (62 : ℝ) ^ (1/3 : ℝ) < ((4 : ℝ) ^ (3 : ℝ)) ^ (1/3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 4 := by rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  exact (not_lt_of_ge (hfour.trans hsc)) hc

/-- Once the two explicit witnesses are in the sublevel, the complete
relative algebraic separation follows for every tensor in the ambient format. -/
theorem target_of_witnesses
    (hlimit : ∀ T : Tensor, ∃ r : ℝ, Filter.Tendsto (rootSequence T) Filter.atTop (nhds r))
    (hx : xWitness ∈ sublevel cutoff) (hy : yWitness ∈ sublevel cutoff) : Target :=
  ⟨fun T N _ => tensorRank_isLeast (power T N), hlimit,
    closed_cover_from_witnesses sublevel_minorVanishing hx hy⟩

end

end NLA.TR23

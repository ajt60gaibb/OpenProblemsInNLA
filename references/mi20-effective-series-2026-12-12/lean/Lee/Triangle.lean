import Lee.Basic

/-!
For each matrix S we use its polar decomposition to construct a supporting
trace functional. Applying it to a sum gives the Schatten triangle inequality
for the MI-20 definition, including rank-deficient matrices.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace Lee
open NLA.MI20 NLA.MI20.Internal
open scoped Matrix ComplexOrder
variable {n m : ℕ} {p : ℝ}

/-- A supporting trace functional, with a positive normalization factor. -/
theorem schatten_support (hp : 1 < p) (S : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (D : Matrix (Fin n) (Fin n) ℂ) (c : ℝ), 0 < c ∧
      ‖Matrix.trace (D * S)‖ = c * schattenNorm p S ∧
      ∀ B, ‖Matrix.trace (D * B)‖ ≤ c * schattenNorm p B := by
  rcases (schattenNorm_nonneg p S).eq_or_lt with hz | hs
  · exact ⟨0, 1, one_pos, by simp [← hz], fun B => by simp [schattenNorm_nonneg]⟩
  let q := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ht : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    unfold q
    field_simp
    ring
  obtain ⟨U,hu⟩ := NLA.MI20.exists_unitary_mul_matrixAbs S
  have h := NLA.MI20.matrixAbs_posSemidef S
  let P := spectralFun h.isHermitian
    (fun x => if 0 < x then ((x ^ (p-1) : ℝ) : ℂ) else 0)
  let D := P * ((star U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hq : schattenNorm q D = schattenNorm p S ^ (p-1) := by
    unfold D P
    rw [schattenNorm_mul_unitary, schattenNorm_spectralFun_rpow h ht hpq.symm.pos,
      show (p-1) * q = p from mul_div_cancel₀ _ ht.ne', schattenNorm_matrixAbs]
  refine ⟨D, schattenNorm q D, by rw [hq]; exact Real.rpow_pos_of_pos hs _, ?_,
    fun B => NLA.MI20.norm_trace_mul_le_schattenHolder D B hpq⟩
  have hd : D * S = spectralFun h.isHermitian
      (fun x => if 0 < x then ((x ^ p : ℝ) : ℂ) else 0) := by
    unfold D P
    conv_lhs => arg 2; rw [hu]
    rw [Unitary.coe_star, Matrix.mul_assoc,
      ← Matrix.mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ)),
      Unitary.coe_star_mul_self, Matrix.one_mul]
    conv_lhs => arg 2; rw [← spectralFun_id h.isHermitian]
    rw [spectralFun_mul]
    congr 1
    ext x
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte]
      norm_cast
      conv_rhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hx, Real.rpow_one]
    · simp [hx]
  have htr : Matrix.trace (D * S) = ((schattenNorm p S ^ p : ℝ) : ℂ) := by
    rw [hd, trace_spectralFun, ← schattenNorm_matrixAbs p S, schattenNorm_posSemidef h p,
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (h.eigenvalues_nonneg i) p),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : 0 < h.isHermitian.eigenvalues i
    · simp [hx]
    · have h0 := le_antisymm (not_lt.mp hx) (h.eigenvalues_nonneg i)
      simp [h0, Real.zero_rpow hp0.ne']
  rw [htr, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le p), hq,
    Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']

theorem schatten_triangle (hp : 1 < p) (A B : Matrix (Fin n) (Fin n) ℂ) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  obtain ⟨D, c, hc, h, hd⟩ := schatten_support hp (A+B)
  apply le_of_mul_le_mul_left _ hc
  rw [← h, Matrix.mul_add, Matrix.trace_add, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hd A) (hd B))

theorem schatten_sum_le (hp : 1 < p) (A : Tuple m n) :
    schattenNorm p (∑ i, A i) ≤ ∑ i, schattenNorm p (A i) := by
  obtain ⟨D, c, hc, h, hd⟩ := schatten_support hp (∑ i, A i)
  apply le_of_mul_le_mul_left _ hc
  rw [← h, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hd (A i))

end Lee

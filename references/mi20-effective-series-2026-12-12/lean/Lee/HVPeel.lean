import Lee.HVDefs

/-! Reflection of one determinant zero across the real axis. The construction
only uses polynomial matrices. A constant unitary isolates a row divisible
by the linear factor, so no rational functions are needed. -/
set_option autoImplicit false
noncomputable section
namespace Lee.HV
open Matrix Polynomial
open scoped Matrix ComplexOrder MatrixOrder
variable {n : ℕ}

private theorem rotate_zero_row {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.det = 0) :
    ∃ (E : Matrix (Fin n) (Fin n) ℂ) (i : Fin n), Eᴴ * E = 1 ∧ ∀ j, (E*A) i j = 0 := by
  have hh := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  have hd : (A * Aᴴ).det = 0 := by rw [Matrix.det_mul, ha, zero_mul]
  rw [hh.det_eq_prod_eigenvalues] at hd
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hd
  let U := star hh.eigenvectorUnitary
  let E := (U : Matrix (Fin n) (Fin n) ℂ)
  have he : E * (A * Aᴴ) * Eᴴ = diagonal (RCLike.ofReal ∘ hh.eigenvalues) :=
    hh.conjStarAlgAut_star_eigenvectorUnitary
  have he' : (E*A) * (E*A)ᴴ = diagonal (RCLike.ofReal ∘ hh.eigenvalues) := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc E A Aᴴ, he]
  have hi' : ((E*A) * (E*A)ᴴ) i i = 0 := by
    rw [he', diagonal_apply_eq]
    exact hi
  have hz : (E*A) i = 0 := dotProduct_self_star_eq_zero.mp hi'
  exact ⟨E,i,Unitary.coe_star_mul_self U,fun j => congrFun hz j⟩

private def rowFactor (i : Fin n) (w : ℂ) :=
  diagonal (fun j => if i = j then X - C w else 1)

private theorem rowFactor_det (i : Fin n) (w : ℂ) :
    (rowFactor i w).det = X - C w := by
  simp [rowFactor, Matrix.det_diagonal]

private theorem rowFactor_div {A : Matrix (Fin n) (Fin n) ℂ[X]} {i : Fin n} {w : ℂ}
    (h : ∀ j, ev w A i j = 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ[X], A = rowFactor i w * B := by
  have hd (j : Fin n) : X - C w ∣ A i j := dvd_iff_isRoot.mpr (h j)
  choose q hq using hd
  refine ⟨Matrix.of fun k j => if i = k then q j else A k j, ?_⟩
  ext k j
  rw [rowFactor, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hk : i = k
  · subst k
    simp only [ite_true, hq]
  · simp [hk]

private theorem rowFactor_eval (i : Fin n) (w z : ℂ) :
    ev z (rowFactor i w) = diagonal (fun j => if i = j then z-w else 1) := by
  ext k j
  rw [ev_apply, rowFactor]
  by_cases hk : k = j
  · subst j
    by_cases h : i = k <;> simp [h]
  · simp [hk]

private theorem rowFactor_gram (i : Fin n) (w : ℂ) (t : ℝ) :
    (ev t (rowFactor i (star w)))ᴴ * ev t (rowFactor i (star w)) =
      (ev t (rowFactor i w))ᴴ * ev t (rowFactor i w) := by
  have he : (ev t (rowFactor i w))ᴴ = ev t (rowFactor i (star w)) := by
    rw [rowFactor_eval, rowFactor_eval]
    ext k j
    rw [conjTranspose_apply]
    by_cases hk : k = j
    · subst j
      by_cases h : i = k <;> simp [h]
    · simp [hk, Ne.symm hk]
  rw [← he, conjTranspose_conjTranspose, he, rowFactor_eval, rowFactor_eval,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun j => mul_comm _ _)

private theorem ev_const (E : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    ev z (C.mapMatrix E) = E := by
  ext i j
  change (C (E i j)).eval z = E i j
  rw [eval_C]

/-- Replace a single occurrence of the determinant root w by its conjugate.
At every real parameter the Gram matrix stays unchanged. -/
theorem peel {n : ℕ} (_hn : 0 < n) {S : Matrix (Fin n) (Fin n) (Polynomial ℂ)}
    {w : ℂ} (hw : S.det.eval w = 0) :
    ∃ T : Matrix (Fin n) (Fin n) (Polynomial ℂ),
      (∀ t : ℝ, (ev t T)ᴴ * ev t T = (ev t S)ᴴ * ev t S) ∧
      ∃ c : ℂ, c ≠ 0 ∧ (X - C w)*T.det = C c * (X - C (star w)) * S.det := by
  rw [← ev_det] at hw
  obtain ⟨E,i,hu,hi⟩ := rotate_zero_row hw
  let R := C.mapMatrix E * S
  have hr (z : ℂ) : ev z R = E * ev z S := by unfold R; rw [map_mul, ev_const]
  obtain ⟨B,hb⟩ := rowFactor_div (A := R) (i:=i) (w:=w) (by rw [hr]; exact hi)
  refine ⟨rowFactor i (star w) * B, ?_, E.det, ?_, ?_⟩
  · intro t
    have hg : (ev t R)ᴴ * ev t R = (ev t S)ᴴ * ev t S := by
      rw [hr, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Eᴴ E, hu,
        Matrix.mul_one]
    rw [← hg, hb, map_mul, map_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (ev t (rowFactor i (star w))),
      rowFactor_gram, ← Matrix.mul_assoc]
  · intro h
    have hd := congrArg Matrix.det hu
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  · have hd := congrArg Matrix.det hb
    dsimp only [R] at hd
    rw [Matrix.det_mul, Matrix.det_mul, rowFactor_det, ← RingHom.map_det] at hd
    rw [Matrix.det_mul, rowFactor_det, mul_left_comm, ← hd]
    ring

end Lee.HV

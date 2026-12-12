import Lee.HVDefs

/-! Polynomial Gram factor up to a scalar positive on the real axis.
At each step we clear the scalar pivot in the Schur complement. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Lee.HV
open Matrix Polynomial
open scoped Matrix ComplexOrder

variable {n : ℕ}

private def schurLift (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Matrix (Fin (n+1)) (Fin n) ℂ :=
  Matrix.of (Fin.cons (fun j => -(A 0 0)⁻¹ * A 0 j.succ)
    (fun i j => if i = j then 1 else 0))

private theorem schurLift_injective (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Function.Injective (schurLift A).mulVec := by
  intro u v huv
  funext i
  have hh := congrFun huv i.succ
  simpa [Matrix.mulVec, dotProduct, schurLift, ite_mul] using hh

private theorem mul_schurLift (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (j : Fin n) :
    (A * schurLift A) i j = A i 0 * (-(A 0 0)⁻¹ * A 0 j.succ) + A i j.succ := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, schurLift, mul_ite]

private theorem schur_posDef {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    (ha : A.PosDef) :
    (Matrix.of fun i j : Fin n =>
      A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ).PosDef := by
  have hd : 0 < A 0 0 := ha.diag_pos
  have hz (j : Fin n) : (A * schurLift A) 0 j = 0 := by
    rw [mul_schurLift, ← mul_assoc, mul_neg, mul_inv_cancel₀ hd.ne']
    ring
  have hc := (ha.conjTranspose_mul_mul_same (schurLift_injective A)).smul hd
  rw [Matrix.mul_assoc] at hc
  suffices hh : A 0 0 • ((schurLift A)ᴴ * (A * schurLift A)) =
      Matrix.of (fun i j : Fin n =>
        A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) by rwa [hh] at hc
  ext i j : 2
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_succ, hz,
    mul_zero, zero_add]
  have hsum : (∑ k : Fin n, (schurLift A)ᴴ i k.succ * (A * schurLift A) k.succ j) =
      (A * schurLift A) i.succ j := by
    simp [Matrix.conjTranspose_apply, schurLift, apply_ite star, ite_mul]
  rw [hsum, mul_schurLift, Matrix.of_apply]
  field_simp [hd.ne']
  ring

private def gramPack {R : Type} [Mul R] [Zero R]
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (T : Matrix (Fin n) (Fin n) R) (f : R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.cons (fun j => f * M 0 j) (fun i => Fin.cons 0 (fun j => T i j)))

private theorem gramPack_ev
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℂ))
    (T : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (f : Polynomial ℂ) (z : ℂ) :
    ev z (gramPack M T f) = gramPack (ev z M) (ev z T) (f.eval z) := by
  ext i j : 2
  cases i using Fin.cases with
  | zero => simp [ev_apply, gramPack, eval_mul]
  | succ k =>
    cases j using Fin.cases <;> simp [ev_apply, gramPack]

private theorem gramPack_gram
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (T : Matrix (Fin n) (Fin n) ℂ)
    (f g : ℂ) (ha : A.IsHermitian) (hf : star f * f = g)
    (ht : Tᴴ * T = g • (Matrix.of fun i j : Fin n =>
      A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ)) :
    (gramPack A T f)ᴴ * gramPack A T f = (g * A 0 0) • A := by
  have hs (i j : Fin (n+1)) :
      star (f * A 0 i) * (f * A 0 j) = g * A i 0 * A 0 j := by
    rw [star_mul, ha.apply, ← hf]
    ring
  ext i j : 2
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.conjTranspose_apply, gramPack, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ, hs]
  cases i using Fin.cases with
  | zero => simp
  | succ k =>
    cases j using Fin.cases with
    | zero => simp; ring
    | succ l =>
      have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B k l) ht
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply] at h
      simp only [Fin.cons_succ]
      rw [h]
      ring

/-- A square polynomial Gram factor after clearing a scalar positive on the real axis. -/
theorem gram (hf : ScalarFactor) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (hm : ∀ t : ℝ, (ev t M).PosDef) :
    ∃ (S : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (g : Polynomial ℂ),
      ∀ t : ℝ, 0 < g.eval (t:ℂ) ∧ (ev t S)ᴴ * ev t S = g.eval (t:ℂ) • ev t M := by
  induction n with
  | zero =>
    exact ⟨0, 1, fun _ => ⟨by simp, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    let K := Matrix.of fun i j : Fin n =>
      M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ
    have hk (t : ℝ) : ev t K = (Matrix.of fun i j : Fin n =>
        ev t M 0 0 * ev t M i.succ j.succ - ev t M i.succ 0 * ev t M 0 j.succ) := by
      ext i j : 2
      simp only [ev_apply, K, Matrix.of_apply, eval_sub, eval_mul]
    have hk' (t : ℝ) : (ev t K).PosDef := by
      rw [hk]
      exact schur_posDef (hm t)
    obtain ⟨T, g, hg⟩ := ih K hk'
    obtain ⟨f, h⟩ := hf g (fun t => (hg t).1)
    refine ⟨gramPack M T f, g * M 0 0, ?_⟩
    intro t
    rw [eval_mul, ← ev_apply _ M 0 0, gramPack_ev]
    refine ⟨mul_pos (hg t).1 (hm t).diag_pos, ?_⟩
    exact gramPack_gram _ _ _ _ (hm t).isHermitian (h t)
      (by rw [(hg t).2, hk])

end Lee.HV

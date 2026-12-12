import Lee.BiDef

/-! The regularized determinant has degree at most its order in each of
the two variables. Conjugate symmetry gives a Hermitian coefficient array.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Lee.Phase
open Matrix
open scoped Matrix ComplexConjugate

namespace Bi

def HasDegree (n : ℕ) (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ G : Coeff n, ∀ x y, torus G x y = f x y

variable {m n : ℕ} {f g : ℂ → ℂ → ℂ}

theorem torus_add (G H : Coeff n) (x y : ℂ) :
    torus (G+H) x y = torus G x y + torus H x y := by
  simp only [torus, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem torus_smul (c : ℂ) (G : Coeff n) (x y : ℂ) :
    torus (c • G) x y = c * torus G x y := by
  simp only [torus, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem HasDegree.add (hf : HasDegree n f) (hg : HasDegree n g) :
    HasDegree n (fun x y => f x y + g x y) := by
  obtain ⟨G,hG⟩ := hf
  obtain ⟨H,hH⟩ := hg
  exact ⟨G+H,fun x y => by rw [torus_add, hG, hH]⟩

theorem HasDegree.smul (c : ℂ) (hf : HasDegree n f) :
    HasDegree n (fun x y => c * f x y) := by
  obtain ⟨G,hG⟩ := hf
  exact ⟨c • G,fun x y => by rw [torus_smul, hG]⟩

theorem monomial (z : ℂ) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    HasDegree n (fun x y => z * x^a * y^b) := by
  let i : Fin (n+1) := ⟨a,Nat.lt_succ_of_le ha⟩
  let j : Fin (n+1) := ⟨b,Nat.lt_succ_of_le hb⟩
  refine ⟨Matrix.of (fun r c => if r = i then if c = j then z else 0 else 0),?_⟩
  intro x y
  unfold torus
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [i,j]
    · intro k _ h
      simp [h]
    · simp
  · intro k _ h
    simp [h]
  · simp

theorem constant (n : ℕ) (z : ℂ) : HasDegree n (fun _ _ => z) := by
  simpa only [pow_zero,mul_one] using monomial z (Nat.zero_le n) (Nat.zero_le n)

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ → ℂ)
    (hf : ∀ i, HasDegree n (f i)) : HasDegree n (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant n 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

theorem HasDegree.mul (hf : HasDegree n f) (hg : HasDegree m g) :
    HasDegree (n+m) (fun x y => f x y * g x y) := by
  obtain ⟨G,hG⟩ := hf
  obtain ⟨H,hH⟩ := hg
  simp_rw [← hG, ← hH, torus, Finset.sum_mul, Finset.mul_sum]
  apply sum
  intro a
  apply sum
  intro b
  apply sum
  intro c
  apply sum
  intro d
  have hh := monomial (G a b * H c d) (show (a:ℕ)+c ≤ n+m by omega)
    (show (b:ℕ)+d ≤ n+m by omega)
  obtain ⟨K,hK⟩ := hh
  refine ⟨K,fun x y => ?_⟩
  simp only [hK, pow_add]
  ring

theorem prod {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ → ℂ)
    (hf : ∀ i, HasDegree 1 (f i)) :
    HasDegree s.card (fun x y => ∏ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.card_empty, Finset.prod_empty] using constant 0 1
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    rw [Nat.add_comm]
    exact (hf a).mul ih

theorem bilinear (a b c d : ℂ) :
    HasDegree 1 (fun x y => a + b*x*y + c*x + d*y) := by
  have h₁ := monomial b (le_refl 1) (le_refl 1)
  have h₂ := monomial c (le_refl 1) (Nat.zero_le 1)
  have h₃ := monomial d (Nat.zero_le 1) (le_refl 1)
  simpa only [pow_zero,pow_one,mul_one] using (((constant 1 a).add h₁).add h₂).add h₃

def pencil (H : ℕ) (T : Mat n) (x y : ℂ) : Mat n :=
  ((1:ℂ) + (rad H : ℂ)^2 * x*y) • (1 : Mat n) + ((rad H : ℂ)*x) • T +
    ((rad H : ℂ)*y) • Tᴴ

theorem entry (H : ℕ) (T : Mat n) (i j : Fin n) :
    HasDegree 1 (fun x y => pencil H T x y i j) := by
  obtain ⟨K,hK⟩ := bilinear ((1 : Mat n) i j) ((rad H:ℂ)^2 * (1 : Mat n) i j)
    ((rad H:ℂ) * T i j) ((rad H:ℂ) * Tᴴ i j)
  refine ⟨K, fun x y => ?_⟩
  rw [hK]
  simp only [pencil, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem determinant (H : ℕ) (T : Mat n) : HasDegree n (bidet H T) := by
  change HasDegree n (fun x y => (pencil H T x y).det)
  simp_rw [Matrix.det_apply']
  apply sum
  intro σ
  apply HasDegree.smul
  have hh := prod Finset.univ (fun i x y => pencil H T x y (σ i) i) (fun i => entry H T (σ i) i)
  simpa only [Finset.card_univ, Fintype.card_fin] using hh

theorem torus_star (G : Coeff n) (x y : ℂ) :
    torus Gᴴ x y = conj (torus G (conj y) (conj x)) := by
  unfold torus
  rw [Finset.sum_comm]
  simp only [conjTranspose_apply, Complex.star_def, map_sum, map_mul, map_pow, starRingEnd_self_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bidet_star (H : ℕ) (T : Mat n) (x y : ℂ) :
    conj (bidet H T (conj y) (conj x)) = bidet H T x y := by
  have hh : (pencil H T (conj y) (conj x))ᴴ = pencil H T x y := by
    unfold pencil
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose,
      Complex.star_def, map_mul, map_add, map_one, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [add_right_comm, mul_right_comm ((rad H:ℂ)^2)]
  change star ((pencil H T (conj y) (conj x)).det) = (pencil H T x y).det
  rw [← det_conjTranspose, hh]

end Bi

/-- A determinant of order N gives a polynomial of separate degrees
at most N, with Hermitian coefficient matrix. -/
theorem bidet_coeff (H : ℕ) {N : ℕ} (T : Mat N) :
    ∃ J : Coeff N, J.IsHermitian ∧ ∀ x y : ℂ, torus J x y = bidet H T x y := by
  obtain ⟨G,hG⟩ := Bi.determinant H T
  refine ⟨((1/2:ℂ) • (G+Gᴴ)),?_,?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm Gᴴ G]
    simp
  · intro x y
    rw [Bi.torus_smul, Bi.torus_add, Bi.torus_star, hG, hG, Bi.bidet_star]
    ring

end Lee.Phase

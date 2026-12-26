import NLA.Statements.AV01
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! The orthant counting part of Colbrook's AV-01 characterization.
The solution predicate and exact finite cardinality are the reviewed definitions. -/

set_option autoImplicit false
set_option leancert.trust "kernel"

namespace NLA.Proofs.AV01

open NLA.Computation.BinaryEncoding
open NLA.Statements.AV01

abbrev SignPattern (n : ℕ) := Fin n → Bool

def InOrthant {n : ℕ} (s : SignPattern n) (x : Fin n → ℝ) : Prop :=
  ∀ i, if s i then 0 ≤ x i else x i ≤ 0

/-- A zero coordinate is assigned to the nonnegative side. -/
noncomputable def orthantOf {n : ℕ} (x : Fin n → ℝ) : SignPattern n :=
  fun i => decide (0 ≤ x i)

theorem in_orthantOf {n : ℕ} (x : Fin n → ℝ) : InOrthant (orthantOf x) x := by
  intro i
  by_cases h : 0 ≤ x i
  · simp [orthantOf, h]
  · simp [orthantOf, h, le_of_not_ge h]

/-- The real diagonal entry associated with an orthant sign. -/
def signValue {n : ℕ} (s : SignPattern n) (i : Fin n) : ℝ :=
  if s i then 1 else -1

theorem abs_eq_sign_mul {n : ℕ} {s : SignPattern n} {x : Fin n → ℝ}
    (hx : InOrthant s x) (i : Fin n) : |x i| = signValue s i * x i := by
  have hi := hx i
  cases hs : s i
  · simp [hs] at hi
    simp [signValue, hs, abs_of_nonpos hi]
  · simp [hs] at hi
    simp [signValue, hs, abs_of_nonneg hi]

private def segment {n : ℕ} (x y : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => (1 - t) * x i + t * y i

private theorem segment_in_orthant {n : ℕ} {s : SignPattern n} {x y : Fin n → ℝ}
    (hx : InOrthant s x) (hy : InOrthant s y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    InOrthant s (segment x y t) := by
  intro i
  have h₁ := hx i
  have h₂ := hy i
  have ht₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  cases hs : s i
  · simp [hs] at h₁ h₂ ⊢
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht₀ h₁)
      (mul_nonpos_of_nonneg_of_nonpos ht h₂)
  · simp [hs] at h₁ h₂ ⊢
    exact add_nonneg (mul_nonneg ht₀ h₁) (mul_nonneg ht h₂)

private theorem segment_solution {a : AVInput} {s : SignPattern a.n}
    {x y : Fin a.n → ℝ} (hx : IsSolution a x) (hy : IsSolution a y)
    (hxs : InOrthant s x) (hys : InOrthant s y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsSolution a (segment x y t) := by
  intro i
  have hz := segment_in_orthant hxs hys ht ht'
  have hsum :
      (∑ j, (a.matrix i j : ℝ) * segment x y t j) =
        (1 - t) * (∑ j, (a.matrix i j : ℝ) * x j) +
          t * (∑ j, (a.matrix i j : ℝ) * y j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [segment]
    ring
  have habs :
      |segment x y t i| = (1 - t) * |x i| + t * |y i| := by
    rw [abs_eq_sign_mul hz i, abs_eq_sign_mul hxs i, abs_eq_sign_mul hys i]
    simp only [segment]
    ring
  rw [hsum, habs]
  calc
    _ = (1 - t) * ((∑ j, (a.matrix i j : ℝ) * x j) + |x i|) +
          t * ((∑ j, (a.matrix i j : ℝ) * y j) + |y i|) := by ring
    _ = _ := by rw [hx i, hy i]; ring

private abbrev Solutions (a : AVInput) :=
  {x : Fin a.n → ℝ // IsSolution a x}

private theorem eq_if_same_orthant {a : AVInput} [Finite (Solutions a)]
    {s : SignPattern a.n} {x y : Fin a.n → ℝ} (hx : IsSolution a x) (hy : IsSolution a y)
    (hxs : InOrthant s x) (hys : InOrthant s y) : x = y := by
  classical
  by_contra hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let parameter (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹
  have hp (m : ℕ) : 0 ≤ parameter m := by
    dsimp [parameter]
    positivity
  have hp' (m : ℕ) : parameter m ≤ 1 := by
    change ((m : ℝ) + 1)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let f (m : ℕ) : Solutions a :=
    ⟨segment x y (parameter m), segment_solution hx hy hxs hys (hp m) (hp' m)⟩
  have hf : Function.Injective f := by
    intro m l hml
    have hc : segment x y (parameter m) i = segment x y (parameter l) i :=
      congrArg (fun u : Solutions a => u.val i) hml
    have hproduct : (parameter m - parameter l) * (y i - x i) = 0 := by
      dsimp [segment] at hc
      linear_combination hc
    have hparameter := sub_eq_zero.mp ((mul_eq_zero.mp hproduct).resolve_right
      (sub_ne_zero.mpr hi.symm))
    have hcast : (m : ℝ) = (l : ℝ) := by
      have hinv := inv_injective hparameter
      change (m : ℝ) + 1 = (l : ℝ) + 1 at hinv
      linarith
    exact_mod_cast hcast
  let : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

/-- Exact cardinality forces a unique solution in each closed orthant, and
every solution is strictly inside its orthant. -/
theorem orthant_criterion_forward {a : AVInput} (h : HasExactSolutionCount a) :
    (∀ x, IsSolution a x → ∀ i, x i ≠ 0) ∧
      (∀ s : SignPattern a.n, ∃! x, IsSolution a x ∧ InOrthant s x) := by
  classical
  obtain ⟨e⟩ := h
  let : Fintype (Solutions a) := Fintype.ofEquiv (Fin (2 ^ a.n)) e
  let f (x : Solutions a) : SignPattern a.n := orthantOf x.val
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hy := in_orthantOf y.val
    change orthantOf x.val = orthantOf y.val at hxy
    rw [← hxy] at hy
    exact eq_if_same_orthant x.property y.property (in_orthantOf x.val) hy
  have hcard : Fintype.card (Solutions a) = Fintype.card (SignPattern a.n) := by
    rw [Fintype.card_congr e.symm]
    simp [SignPattern]
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩).2
  have huniq (s : SignPattern a.n) : ∃! x, IsSolution a x ∧ InOrthant s x := by
    obtain ⟨x, hx⟩ := hsurj s
    have hxs : InOrthant s x.val := by
      rw [← hx]
      exact in_orthantOf x.val
    exact ⟨x.val, ⟨x.property, hxs⟩, fun y hy =>
      eq_if_same_orthant hy.1 x.property hy.2 hxs⟩
  refine ⟨?_, huniq⟩
  intro x hx i hi
  let flipped (j : Fin a.n) := if j = i then !(orthantOf x j) else orthantOf x j
  have hxf : InOrthant flipped x := by
    intro j
    by_cases hji : j = i
    · subst j
      simp [flipped, hi]
    · simpa [flipped, hji] using in_orthantOf x j
  obtain ⟨y, hy⟩ := hsurj flipped
  have hyf : InOrthant flipped y.val := by
    rw [← hy]
    exact in_orthantOf y.val
  have hxy := eq_if_same_orthant hx y.property hxf hyf
  have hv := congrFun hy i
  simp [f, ← hxy, flipped] at hv

/-- If each closed orthant contains one solution and all solutions avoid its
boundary, the reviewed finite cardinality is exactly the number of orthants. -/
theorem orthant_criterion_backward {a : AVInput}
    (hstrict : ∀ x, IsSolution a x → ∀ i, x i ≠ 0)
    (horthants : ∀ s : SignPattern a.n, ∃! x, IsSolution a x ∧ InOrthant s x) :
    HasExactSolutionCount a := by
  classical
  let f (x : Solutions a) : SignPattern a.n := orthantOf x.val
  have hinj : Function.Injective f := by
    intro x y hxy
    have hy := in_orthantOf y.val
    change orthantOf x.val = orthantOf y.val at hxy
    rw [← hxy] at hy
    obtain ⟨z, _, hz⟩ := horthants (orthantOf x.val)
    apply Subtype.ext
    exact (hz x.val ⟨x.property, in_orthantOf x.val⟩).trans (hz y.val ⟨y.property, hy⟩).symm
  have hsurj : Function.Surjective f := by
    intro s
    obtain ⟨x, hx, _⟩ := horthants s
    refine ⟨⟨x, hx.1⟩, ?_⟩
    funext i
    have hi := hx.2 i
    have hn := hstrict x hx.1 i
    cases hs : s i
    · simp [hs] at hi
      have hlt := lt_of_le_of_ne hi hn
      simp [f, orthantOf, not_le.mpr hlt]
    · simp [hs] at hi
      simp [f, orthantOf, hi]
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (SignPattern a.n) = 2 ^ a.n by simp [SignPattern])
  exact ⟨e.symm.trans (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

#assert_trust kernel orthant_criterion_forward
#assert_trust kernel orthant_criterion_backward
#print axioms orthant_criterion_forward
#print axioms orthant_criterion_backward

end NLA.Proofs.AV01

import Lee.Localize

/-!
The same localization estimate handles the positive and negative traces.
Conjugating by a permutation transports it to arbitrary finite index sets,
including a sum of two copies for the block linearization.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Matrix Lee.Block
open scoped Matrix ComplexOrder MatrixOrder

/-- Localization for the positive trace power on a specified index type. -/
def PosBand (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℕ) (p ε : ℝ) : Prop :=
  ∀ {B : Matrix ι ι ℂ} {g : ι → ℝ} {ψ : Fin l → ι → ℝ},
    (∀ i, 0 ≤ g i) → B ≤ diagonal (fun i => (g i:ℂ)) →
    -B ≤ diagonal (fun i => (g i:ℂ)) → B.IsHermitian → (∀ i b, 0 ≤ ψ i b) →
    (∀ b, ∑ i, ψ i b ^ 2 = 1) →
    (∀ b c, 0 < g c → g c ≤ g b →
      (1-∑ i, ψ i b * ψ i c)^2 * g c ≤ ε^2 * g b) →
    let W := fun i => diagonal fun b => ((ψ i b ^ (1 / p) : ℝ) : ℂ)
    |posTrace p B - ∑ i, posTrace p (W i * B * W i)| ≤ 4 * ε * (∑ i, g i ^ p)

/-- Localization for the negative trace power on a specified index type. -/
def NegBand (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℕ) (p ε : ℝ) : Prop :=
  ∀ {B : Matrix ι ι ℂ} {g : ι → ℝ} {ψ : Fin l → ι → ℝ},
    (∀ i, 0 ≤ g i) → B ≤ diagonal (fun i => (g i:ℂ)) →
    -B ≤ diagonal (fun i => (g i:ℂ)) → B.IsHermitian → (∀ i b, 0 ≤ ψ i b) →
    (∀ b, ∑ i, ψ i b ^ 2 = 1) →
    (∀ b c, 0 < g c → g c ≤ g b →
      (1-∑ i, ψ i b * ψ i c)^2 * g c ≤ ε^2 * g b) →
    let W := fun i => diagonal fun b => ((ψ i b ^ (1 / p) : ℝ) : ℂ)
    |negTrace p B - ∑ i, negTrace p (W i * B * W i)| ≤ 4 * ε * (∑ i, g i ^ p)

theorem pos_band_reindex {l : ℕ} {p ε : ℝ} (h : ∀ n : ℕ, PosBand (Fin n) l p ε)
    {ι : Type} [Fintype ι] [DecidableEq ι] : PosBand ι l p ε := by
  intro B g ψ hg h1 h2 hb hψ hn hd W
  let e := (Fintype.equivFin ι).symm
  have move {A : Matrix ι ι ℂ} (ha : A ≤ diagonal (fun i => (g i:ℂ))) :
      A.submatrix e e ≤ diagonal (fun i => (g (e i):ℂ)) := by
    have hh := (Matrix.le_iff.mp ha).submatrix e
    simpa only [Matrix.le_iff, submatrix_sub, Pi.sub_apply, submatrix_diagonal_equiv,
      Function.comp_def] using hh
  have m₂ := move h2
  rw [submatrix_neg, Pi.neg_apply, Pi.neg_apply] at m₂
  have hh := h (Fintype.card ι) (B:=B.submatrix e e) (g:=g ∘ e)
    (ψ:=fun i => ψ i ∘ e)
    (fun i => hg (e i)) (move h1) m₂ (hb.submatrix e)
    (fun i b => hψ i (e b)) (fun b => hn (e b)) (fun b c => hd (e b) (e c))
  have htrace (A : Matrix ι ι ℂ) : posTrace p (A.submatrix e e) = posTrace p A := by
    change posTrace p (reindex (Fintype.equivFin ι) (Fintype.equivFin ι) A) = _
    rw [posTrace, posTrace, spectralSum, spectralSum, Matrix.charpoly_reindex]
  have hw (i : Fin l) :
      diagonal (fun b => ((ψ i (e b) ^ (1 / p) : ℝ) : ℂ)) = (W i).submatrix e e :=
    (submatrix_diagonal_equiv (fun b => ((ψ i b ^ (1 / p) : ℝ) : ℂ)) e).symm
  simpa only [Function.comp_apply, hw, submatrix_mul_equiv, htrace,
    Equiv.sum_comp e (fun i => g i ^ p)] using hh

theorem pos_to_neg {l : ℕ} {p ε : ℝ} (h : ∀ n : ℕ, PosBand (Fin n) l p ε)
    {ι : Type} [Fintype ι] [DecidableEq ι] : NegBand ι l p ε := by
  intro B g ψ hg h1 h2 hb hψ hn hd W
  have ht (A : Matrix ι ι ℂ) : posTrace p (-A) = negTrace p A := by
    rw [posTrace, negTrace, spectralSum, spectralSum, roots_charpoly_neg, Multiset.map_map]
    rfl
  have hh := pos_band_reindex h (B:=-B) (g:=g) (ψ:=ψ) hg h2
    (by rw [neg_neg]; exact h1) hb.neg hψ hn hd
  simpa only [Matrix.mul_neg, Matrix.neg_mul, ht] using hh

end Lee.Cert

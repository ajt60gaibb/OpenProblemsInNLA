import Lee.Model
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
Neutrality is a spectral property of a Hermitian matrix, including when
the index sets of the two realizations differ.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Neutral
open scoped Matrix ComplexOrder MatrixOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {m : ℕ}

private theorem neutral_transport {R : Matrix κ κ ℂ}
    (F : Matrix κ κ ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ)
    (hn : IsNeutral m R) : IsNeutral m (F R) := by
  obtain ⟨E,he,ho,hs,h⟩ := hn
  refine ⟨fun i => F (E i), fun i => (he i).isSelfAdjoint.map F, ?_, ?_, ?_⟩
  · intro i j
    rw [← map_mul, ho]
    split <;> simp
  · rw [← map_sum, hs, map_one]
  · intro i
    rw [← map_mul, ← map_mul, h, map_zero]

private theorem neutral_of_spec_same {Q R : Matrix ι ι ℂ} (hq : Q.IsHermitian)
    (hr : R.IsHermitian) (he : spec Q = spec R) (hn : IsNeutral m R) : IsNeutral m Q := by
  have hs : hq.eigenvalues₀ = hr.eigenvalues₀ := by
    change Q.charpoly.roots.map RCLike.re = R.charpoly.roots.map RCLike.re at he
    rw [← List.ofFn_inj, ← hq.sort_roots_charpoly_eq_eigenvalues₀,
      ← hr.sort_roots_charpoly_eq_eigenvalues₀, he]
  have hev : hq.eigenvalues = hr.eigenvalues := by
    unfold Matrix.IsHermitian.eigenvalues
    rw [hs]
  let U := Unitary.conjStarAlgAut ℂ _ hr.eigenvectorUnitary
  let V := Unitary.conjStarAlgAut ℂ _ hq.eigenvectorUnitary
  let F := U.symm.trans V
  have hf : F R = Q := by
    have hh := hr.spectral_theorem
    rw [← hev] at hh
    change V (U.symm R) = Q
    rw [hh]
    simpa only [show U = Unitary.conjStarAlgAut ℂ _ hr.eigenvectorUnitary from rfl,
      StarAlgEquiv.symm_apply_apply] using hq.spectral_theorem.symm
  exact hf ▸ neutral_transport F hn

theorem neutral_of_spec {Q : Matrix ι ι ℂ} {R : Matrix κ κ ℂ} (hq : Q.IsHermitian)
    (hr : R.IsHermitian) (he : spec Q = spec R) (hn : IsNeutral m R) : IsNeutral m Q := by
  have hcard : Fintype.card κ = Fintype.card ι := by
    simpa only [spec, hr.roots_charpoly_eq_eigenvalues, hq.roots_charpoly_eq_eigenvalues,
      Multiset.card_map, Finset.card_val, Finset.card_univ] using congrArg Multiset.card he.symm
  let e := Fintype.equivOfCardEq hcard
  let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
  have hr' : (F R).IsHermitian := hr.isSelfAdjoint.map F
  apply neutral_of_spec_same hq hr' _ (neutral_transport F hn)
  change spec Q = spec (reindex e e R)
  unfold spec
  rw [charpoly_reindex]
  exact he

end Lee.Pair

import NLA.NR02.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Order.Filter.Finite

namespace NLA.NR02

open scoped BigOperators Topology
open Filter Set

variable {ι κ : Type*} [Fintype ι]

private theorem factorization_in_boxes {r : ℕ} {B : ℝ} {X : Matrix ι κ ℝ}
    (hX : HasNonnegativeFactorization X r) (hB : ∀ c, ∑ i, X i c ≤ B) :
    ∃ W : Matrix ι (Fin r) ℝ, ∃ H : Matrix (Fin r) κ ℝ,
      W ∈ (Icc (0 : ℝ) 1).matrix ∧ H ∈ (Icc (0 : ℝ) B).matrix ∧ W * H = X := by
  classical
  obtain ⟨W, H, hW, hH, heq⟩ := hX
  let s (a : Fin r) : ℝ := ∑ i, W i a
  have hs (a) : 0 ≤ s a := Finset.sum_nonneg (fun i _ ↦ hW i a)
  have hWs (i a) : W i a ≤ s a :=
    Finset.single_le_sum (fun j _ ↦ hW j a) (Finset.mem_univ i)
  refine ⟨fun i a ↦ W i a / s a, fun a c ↦ s a * H a c, ?_, ?_, ?_⟩
  · intro i a
    change 0 ≤ W i a / s a ∧ W i a / s a ≤ 1
    refine ⟨div_nonneg (hW i a) (hs a), ?_⟩
    by_cases hz : s a = 0
    · simp [hz]
    · exact (div_le_one (lt_of_le_of_ne (hs a) (Ne.symm hz))).mpr (hWs i a)
  · intro a c
    change 0 ≤ s a * H a c ∧ s a * H a c ≤ B
    refine ⟨mul_nonneg (hs a) (hH a c), ?_⟩
    calc
      s a * H a c = ∑ i, W i a * H a c := Finset.sum_mul _ _ _
      _ ≤ ∑ i, X i c := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        convert Finset.single_le_sum (fun g _ ↦ mul_nonneg (hW i g) (hH g c))
          (Finset.mem_univ a) using 1
        exact congrFun (congrFun heq i) c
      _ ≤ B := hB c
  · ext i c
    change (∑ a, W i a / s a * (s a * H a c)) = X i c
    calc
      _ = ∑ a, W i a * H a c := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hz : s a = 0
        · have hw0 : W i a = 0 := le_antisymm (hz ▸ hWs i a) (hW i a)
          simp [hw0]
        · rw [← mul_assoc, div_mul_cancel₀ _ hz]
      _ = X i c := (congrFun (congrFun heq i) c).symm

variable [Fintype κ]

/-- A limit of matrices with a fixed-width real nonnegative factorization still has one.
Generator columns are normalized by their nonnegative coordinate sums. -/
theorem isClosed_hasNonnegativeFactorization (r : ℕ) :
    IsClosed {X : Matrix ι κ ℝ | HasNonnegativeFactorization X r} := by
  classical
  let S : Set (Matrix ι κ ℝ) := {X | HasNonnegativeFactorization X r}
  change IsClosed S
  refine isClosed_of_closure_subset fun X hx ↦ ?_
  let B : ℝ := 1 + ∑ c, |∑ i, X i c|
  have hB (c : κ) : ∑ i, X i c < B := by
    have h := Finset.single_le_sum (fun c (_ : c ∈ Finset.univ) ↦
      abs_nonneg (∑ i, X i c)) (Finset.mem_univ c)
    exact (le_abs_self _).trans_lt (lt_of_le_of_lt h (lt_one_add _))
  let K : Set (Matrix ι (Fin r) ℝ × Matrix (Fin r) κ ℝ) :=
    (Icc (0 : ℝ) 1).matrix ×ˢ (Icc (0 : ℝ) B).matrix
  let f : Matrix ι (Fin r) ℝ × Matrix (Fin r) κ ℝ → Matrix ι κ ℝ := fun p ↦ p.1 * p.2
  have hK : IsCompact K := (isCompact_Icc.matrix).prod (isCompact_Icc.matrix)
  have hf : Continuous f := continuous_fst.matrix_mul continuous_snd
  have : NeBot (𝓝[S] X) := mem_closure_iff_nhdsWithin_neBot.1 hx
  have ht : Tendsto (fun Y : Matrix ι κ ℝ ↦ Y) (𝓝[S] X) (𝓝 X) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ Y in 𝓝[S] X, ∀ c, ∑ i, Y i c ≤ B := by
    rw [eventually_all]
    intro c
    have hcont : Continuous (fun Y : Matrix ι κ ℝ ↦ ∑ i, Y i c) :=
      continuous_finsetSum _ (fun i _ ↦ continuous_id.matrix_elem i c)
    exact (hcont.continuousAt.tendsto.comp ht).eventually_le_const (hB c)
  have himage : ∀ᶠ Y in 𝓝[S] X, Y ∈ f '' K := by
    filter_upwards [eventually_mem_nhdsWithin, he] with Y hY hYB
    obtain ⟨W, H, hW, hH, heq⟩ := factorization_in_boxes (X := Y) hY hYB
    exact ⟨(W, H), ⟨hW, hH⟩, heq⟩
  obtain ⟨⟨W, H⟩, ⟨hW, hH⟩, eq⟩ := (hK.image hf).isClosed.mem_of_tendsto ht himage
  exact ⟨W, H, fun i a ↦ (hW i a).1, fun a c ↦ (hH a c).1, eq.symm⟩

end NLA.NR02

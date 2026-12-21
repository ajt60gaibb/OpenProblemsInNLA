import Lee.PhaseDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Counting zeros of a continuous real function from alternating signs at phase levels. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Real Set

/-- If all indices strictly below a cut have value less than the cut, up to one unit of
rounding, and the complementary indices satisfy the reverse estimate, counting the
indices gives the same one-unit error. -/
theorem count_cut {n : ℕ} (S : Finset (Fin n)) {s : ℝ} (hs : 0 ≤ s)
    (ht : s ≤ n) (hl : ∀ i ∈ S, (i.val : ℝ) ≤ s)
    (hr : ∀ i ∉ S, s ≤ (i.val : ℝ) + 1) :
    |(S.card : ℝ) - s| ≤ 1 := by
  have hn : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [abs_le]
  constructor
  · rcases hn.eq_or_lt with h | h
    · rw [h]
      linarith
    let j : Fin n := ⟨S.card,h⟩
    by_contra! h'
    have hsub : Finset.Iic j ⊆ S := by
      intro i hi
      have hle : (i.val : ℝ) ≤ (S.card : ℝ) :=
        Nat.cast_le.mpr (Fin.le_def.mp (Finset.mem_Iic.mp hi))
      by_contra hni
      linarith [hr i hni]
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact (Nat.not_succ_le_self S.card) hcard
  · rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h, Nat.cast_zero]
      linarith
    let j : Fin n := ⟨S.card-1, by omega⟩
    have hj : (j.val : ℝ) + 1 = S.card := by
      rw [← Nat.cast_succ, Nat.cast_inj]
      exact Nat.sub_add_cancel h
    by_contra! h'
    have hsub : S ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_Iio, Fin.lt_def]
      apply (Nat.cast_lt (α := ℝ)).mp
      linarith [hl i hi]
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact (Nat.not_le_of_lt (Nat.sub_lt h Nat.one_pos)) hcard

variable {n : ℕ} {f Φ : ℝ → ℝ}

/-- Select a root in the open phase interval between two consecutive sign tests. -/
private theorem bracket_root
    (hc : ContinuousOn f (Icc 0 π)) (hp : ContinuousOn Φ (Icc 0 π))
    (h0 : Φ 0 = 0) (hπ : Φ π = (n:ℝ)*π) (hmon : MonotoneOn Φ (Icc 0 π))
    (h : Alternates n f Φ) (i : Fin n) :
    ∃ x ∈ Ioo (0:ℝ) π, f x = 0 ∧ (i.val:ℝ) * π < Φ x ∧ Φ x < ((i.val:ℝ)+1) * π := by
  have level : ∀ j : ℕ, j ≤ n → ∃ t ∈ Icc (0:ℝ) π, Φ t = (j:ℝ) * π := by
    intro j hj
    apply intermediate_value_Icc pi_pos.le hp
    rw [h0, hπ]
    exact ⟨mul_nonneg (Nat.cast_nonneg j) pi_pos.le,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) pi_pos.le⟩
  obtain ⟨a,ha,ha'⟩ := level i.val i.isLt.le
  obtain ⟨b,hb,hb'⟩ := level i.val.succ i.isLt
  have hab : a < b := hmon.reflect_lt ha hb (by
    rw [ha',hb']
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self _)) pi_pos)
  let g := fun t => (-1:ℝ)^i.val * f t
  have hg : ContinuousOn g (Icc a b) :=
    continuousOn_const.mul (hc.mono (Icc_subset_Icc ha.1 hb.2))
  have hg₀ : 0 < g a := h a ha _ i.isLt.le ha'
  have hg₁ : g b < 0 := by
    have hh := h b hb _ i.isLt hb'
    rw [pow_succ, mul_neg_one, neg_mul] at hh
    exact neg_pos.mp hh
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Ioo' hab.le hg (show 0 ∈ Ioo (g b) (g a)
    from ⟨hg₁,hg₀⟩)
  have he : f x = 0 := (mul_eq_zero.mp hx').resolve_left (pow_ne_zero _ (by norm_num))
  have hxπ : x ∈ Ioo (0:ℝ) π := ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
  have hx'π := Ioo_subset_Icc_self hxπ
  have hex : ∀ j : ℕ, j ≤ n → Φ x ≠ (j:ℝ) * π := by
    intro j hj hj'
    exact (right_ne_zero_of_mul (h x hx'π j hj hj').ne') he
  refine ⟨x,hxπ,he,?_,?_⟩
  · exact lt_of_le_of_ne (ha'.symm.le.trans (hmon ha hx'π hx.1.le)) (hex _ i.isLt.le).symm
  · rw [← Nat.cast_succ]
    exact lt_of_le_of_ne ((hmon hx'π hb hx.2.le).trans hb'.le) (hex _ i.isLt)

/-- Alternation at multiples of π produces distinct ordered zeros whose counting
function differs from the phase divided by π by at most one. -/
theorem phaseCount (_hn : 0 < n)
    (hc : ContinuousOn f (Icc 0 π)) (hp : ContinuousOn Φ (Icc 0 π))
    (h0 : Φ 0 = 0) (hπ : Φ π = (n:ℝ)*π) (hmon : MonotoneOn Φ (Icc 0 π))
    (h : Alternates n f Φ) :
    ∃ w : Fin n → ℝ, Function.Injective w ∧ (∀ i, w i ∈ Ioo 0 π ∧ f (w i) = 0) ∧
      (∀ θ ∈ Icc (0:ℝ) π, |(∑ i, if w i < θ then (1:ℝ) else 0) - Φ θ / π| ≤ 1) := by
  choose w hw hf hl hr using bracket_root hc hp h0 hπ hmon h
  have hw' (i : Fin n) : w i ∈ Icc (0:ℝ) π := Ioo_subset_Icc_self (hw i)
  have hstrict : StrictMono w := by
    intro i j hij
    have he : (i.val:ℝ) + 1 ≤ j.val := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr (Fin.lt_def.mp hij)
    exact hmon.reflect_lt (hw' i) (hw' j) ((hr i).trans_le
      ((mul_le_mul_of_nonneg_right he pi_pos.le).trans (hl j).le))
  refine ⟨w, hstrict.injective, fun i => ⟨hw i,hf i⟩, ?_⟩
  intro θ hθ
  have ht : 0 ≤ Φ θ / π :=
    div_nonneg (h0.symm.le.trans (hmon ⟨le_rfl,pi_pos.le⟩ hθ hθ.1)) pi_pos.le
  have hu : Φ θ / π ≤ n := (div_le_iff₀ pi_pos).mpr
    ((hmon hθ ⟨pi_pos.le,le_rfl⟩ hθ.2).trans hπ.le)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine count_cut _ ht hu ?_ ?_
  · intro i hi
    have hlt : w i < θ := (Finset.mem_filter.mp hi).2
    exact (le_div_iff₀ pi_pos).mpr ((hl i).le.trans (hmon (hw' i) hθ hlt.le))
  · intro i hi
    have hle : θ ≤ w i :=
      le_of_not_gt (fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩))
    exact (div_le_iff₀ pi_pos).mpr ((hmon hθ (hw' i) hle).trans (hr i).le)

end Lee.Phase

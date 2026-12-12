import Lee.Moment
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
The dyadic moments recover every least upper bound of a sampled family.
Continuity of each moment in the exponent is inherited from the samples.
-/

set_option autoImplicit false
open Filter Topology
namespace Lee
variable {α : Type*} (s : ℕ → Finset α)

theorem moment_tendsto (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, f x ≤ C) (hl : ∀ c : ℝ, (∀ i, ∀ x ∈ s i, f x ≤ c) → C ≤ c) :
    Tendsto (moment s f) atTop (𝓝 C) := by
  have hb : BddAbove (Set.range (moment s f)) :=
    ⟨C, by rintro _ ⟨k, rfl⟩; exact moment_le s f hf hC h k⟩
  have ht := tendsto_atTop_ciSup (moment_mono s f hf) hb
  have he : (⨆ i, moment s f i) = C := by
    refine le_antisymm (ciSup_le (moment_le s f hf hC h)) (hl _ ?_)
    intro i x hx
    have hw : 0 < atomWeight s i := atomWeight_pos s ⟨x, hx⟩
    have hpow : Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℝ) by norm_num))
    have hlim : Tendsto (fun k : ℕ => atomWeight s i ^ (((2 : ℝ)^k)⁻¹) * f x)
        atTop (𝓝 (f x)) := by
      simpa only [Real.rpow_zero, one_mul] using
        (tendsto_const_nhds.rpow hpow (Or.inl hw.ne')).mul_const (f x)
    refine le_of_tendsto_of_tendsto hlim ht ?_
    exact (eventually_ge_atTop i).mono fun _ hik => le_moment s f hf hik hx
  rwa [he] at ht

theorem continuousOn_moment (g : ℝ → α → ℝ) {s0 : Set ℝ}
    (hg : ∀ x, ContinuousOn (fun p => g p x) s0) (k : ℕ) :
    ContinuousOn (fun p => moment s (g p) k) s0 := by
  unfold moment massMoment
  refine ContinuousOn.rpow_const (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun x _ =>
      continuousOn_const.mul ((hg x).pow (2^k : ℕ))) ?_
  exact fun _ _ => Or.inr (by positivity)

/-- Explicit approximation of every previously sampled value.
This estimate bounds the averaging loss and contains no untested matrix orders. -/
theorem moment_grid_error (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {C : ℝ} (h : ∀ x, f x ≤ C)
    {i k : ℕ} (hik : i ≤ k) {x : α} (hx : x ∈ s i) :
    f x - moment s f k ≤
      C * (((i : ℝ) + 1) * Real.log 2 + Real.log ((s i).card : ℝ)) / 2^k := by
  have hw : 0 < atomWeight s i := atomWeight_pos s ⟨x, hx⟩
  have hc : 1 ≤ ((s i).card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
  let a := ((i : ℝ) + 1) * Real.log 2 + Real.log ((s i).card : ℝ)
  let t := ((2 : ℝ)^k)⁻¹
  have ha : 0 ≤ a := add_nonneg
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (Real.log_nonneg hc)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : Real.log (atomWeight s i) = -a := by
    have hc' : ((s i).card : ℝ) ≠ 0 := (zero_lt_one.trans_le hc).ne'
    rw [atomWeight, Real.log_div (by positivity) hc', Real.log_inv, Real.log_pow]
    unfold a
    push_cast
    ring
  have hlin : 1 - atomWeight s i ^ t ≤ a * t := by
    rw [Real.rpow_def_of_pos hw, he]
    linarith [Real.add_one_le_exp (-a * t)]
  calc
    _ ≤ f x - atomWeight s i ^ t * f x :=
      sub_le_sub_left (le_moment s f hf hik hx) _
    _ = (1 - atomWeight s i ^ t) * f x := by ring
    _ ≤ a * t * C := mul_le_mul hlin (h x) (hf x) (mul_nonneg ha ht)
    _ = _ := by change a * t * C = C * a / 2^k; unfold t; ring

end Lee

import Lee.Direct
import Lee.LogRate
import Lee.MI20

/-!
One finite sum per term suffices for an absolutely convergent representation
of the original all-orders supremum. The rate at a specified order is proved
in Direct.lean. The rate over all orders in the last theorem is conditional.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Direct
open Filter Topology Set
variable {m : ℕ} {p : ℝ}

theorem summable_tol : Summable (fun j => 3 * gridTol j) := by
  have hs := (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹)
    (by norm_num) (by norm_num)).mul_left (3 * ((2:ℝ)⁻¹)^2)
  simpa only [gridTol, ← inv_pow, pow_add, mul_inv, mul_assoc, mul_comm, mul_left_comm] using hs

theorem uniform_along (hm : 1 ≤ m) {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j)
    (ht : Tendsto N atTop atTop) :
    TendstoUniformlyOn (fun j p => term m (N j) p j) (sharp m) atTop (Ioo 1 2) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have h := (ht.eventually
    (Metric.tendstoUniformlyOn_iff.mp (fixed_uniform hm) (ε/2) (half_pos hε)))
  filter_upwards [h, summable_tol.tendsto_atTop_zero.eventually
    (gt_mem_nhds (half_pos hε))] with j hj htol
  intro p hp
  have hb := hj p (show p ∈ Icc (1:ℝ) 2 from ⟨hp.1.le, hp.2.le⟩)
  obtain ⟨hl,hu⟩ := fixed_error hm (hN j) hp.1 hp.2 j
  apply lt_of_le_of_lt (dist_triangle _ (fixed m (N j) p) _)
  rw [Real.dist_eq (fixed _ _ _), abs_of_nonneg hl]
  exact (add_lt_add hb (hu.trans_lt htol)).trans_eq (add_halves ε)

/-- Any increasing, divergent order schedule works. No rate hypothesis. -/
theorem along (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2)
    {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j) (hmono : Monotone N) (ht : Tendsto N atTop atTop) :
    let u := fun j => term m (N j) p j
    Summable (fun j => |u (j+1) - u j|) ∧
    HasSum (fun j => u (j+1) - u j) (sharp m p - u 0) := by
  let u := fun j => term m (N j) p j
  let f := fun j => fixed m (N j) p
  let e := fun j => f j - u j
  have hf : Monotone f := (fixed_mono hm hp.le hp'.le).comp hmono
  have hft : Tendsto f atTop (𝓝 (sharp m p)) :=
    ((fixed_uniform hm).tendsto_at (show p ∈ Icc (1:ℝ) 2 from ⟨hp.le,hp'.le⟩)).comp ht
  have he (j : ℕ) : 0 ≤ e j ∧ e j ≤ 3 * gridTol j := fixed_error hm (hN j) hp hp' j
  have hse : Summable e := Summable.of_nonneg_of_le (fun j => (he j).1)
    (fun j => (he j).2) summable_tol
  have hse' : Summable (fun j => e (j+1)) := hse.comp_injective Nat.succ_injective
  have hs : Summable (fun j => u (j+1) - u j) := by
    refine ((sums_of_mono hf hft).summable.sub (hse'.sub hse)).congr ?_
    intro j
    simp only [e]
    ring
  refine ⟨hs.abs, hs.hasSum_iff_tendsto_nat.mpr ?_⟩
  simp_rw [Finset.sum_range_sub]
  exact ((uniform_along hm hN ht).tendsto_at (show p ∈ Ioo (1:ℝ) 2 from ⟨hp,hp'⟩)).sub_const _

/-- A small schedule suffices for equality. It needs no explicit dimension estimate. -/
theorem series (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    let u := fun j => term m (j+1) p j
    Summable (fun j => |u (j+1) - u j|) ∧
    sSup (mi20Ratios m p) = u 0 + ∑' j, (u (j+1) - u j) := by
  have hm' : 1 ≤ m := by omega
  obtain ⟨ha,hs⟩ := along hm' hp hp' (N := fun j => j+1) (fun j => Nat.succ_pos j)
    (fun _ _ h => Nat.succ_le_succ h) (tendsto_add_atTop_nat 1)
  refine ⟨ha, ?_⟩
  change sSup (mi20Ratios m p) = term m 1 p 0 + ∑' j, (term m (j+1+1) p (j+1) - term m (j+1) p j)
  rw [hs.tsum_eq, add_sub_cancel]
  exact (mi20 hm hp hp').trans (series_eq_sharp hm' hp.le hp'.le)

/-- A different schedule gives certified two-sided enclosures if the
logarithmic order estimate is supplied. See Lee.effective_series for the discharged form. -/
theorem effective_of_order (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (rate : OrderRate m p) :
    let u := fun j => term m (order m j) p j
    (∀ j, 0 ≤ sharp m p - u j ∧ sharp m p - u j ≤ 3 * gridTol j) ∧
    HasSum (fun j => u (j+1) - u j) (sharp m p - u 0) ∧
    Summable (fun j => |u (j+1) - u j|) := by
  have hm' : 1 ≤ m := by omega
  apply grid_series (α := fun j => Tuple m (order m j))
    (fun j => grid (mesh m (order m j) j) m (order m j))
    (fun _ => ratio p) (fun j => power m (order m j) j) (sharp_le_m hm' hp hp')
    (fun j => power_ne hm' (order_pos _ _) j) (fun _ => size ..)
    (fun _ A _ => ⟨ratio_nonneg _ _, ratio_le_sharp hm' hp hp' A⟩)
  intro j
  obtain ⟨A,hA,h⟩ := witness hm' (order_pos m j) hp hp' j
  exact ⟨A,hA,by linarith [order_gap hm hp hp' rate j]⟩

end Lee.Direct

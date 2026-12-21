import Lee.Amplify
import Lee.Feasible
import Lee.LogConclusion

/-!
The unrestricted Lee constant expressed in terms of just two positive
matrices, subject to one scalar constraint on the spectrum of their
difference. The upper and lower bounds include singular matrices.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Filter Topology Set Matrix Lee.Block
open scoped Matrix ComplexOrder
variable {m n k : ℕ} {u v p : ℝ} {P N : Multiset ℝ}

def required (m n j : ℕ) : ℕ := ampSize (m-1) (n+1) j

theorem finite_transfer (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : Model p n P N u v) (hf : Feasible m p P N)
    (j : ℕ) (hk : required m n j ≤ k) :
    ((j:ℝ)+1)*u ≤ fixed m k p ^ p * (((j:ℝ)+2)*v) := by
  obtain ⟨_,h',he⟩ := balance hm hp h hf
  exact balanced_bound hm hp hp' h' he j hk

theorem finite_loss (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : Model p n P N u v) (hf : Feasible m p P N) (hv : 0 < v)
    (j : ℕ) (hk : required m n j ≤ k) :
    u / v ≤ fixed m k p ^ p + Real.sqrt m / ((j:ℝ)+1) := by
  have hh := finite_transfer hm hp hp' h hf j hk
  have hm' : 1 ≤ m := by omega
  have hh' := (Real.rpow_le_rpow (fixed_isLeast hm' hp.le hp'.le k).1.1
    (Direct.fixed_le_sharp hm' hp hp' k) (zero_lt_one.trans hp).le).trans (sharp_power_sqrt hm' hp hp')
  have hj : 0 < (j:ℝ)+1 := by positivity
  apply (div_le_iff₀ hv).mpr
  rw [add_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hj]
  linarith [mul_le_mul_of_nonneg_right hh' hv.le]

theorem pair_bound (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : Model p n P N u v) (hf : Feasible m p P N) (hv : 0 < v) :
    u / v ≤ sharp m p ^ p := by
  have hm' : 1 ≤ m := by omega
  by_contra! hlt
  have hg := sub_pos.mpr hlt
  obtain ⟨j,hj⟩ := exists_nat_gt (Real.sqrt m / (u/v - sharp m p ^ p))
  have hk := (Real.rpow_le_rpow (fixed_isLeast hm' hp.le hp'.le (required m n j)).1.1
    (Direct.fixed_le_sharp hm' hp hp' _) (zero_lt_one.trans hp).le)
  have he := finite_loss hm hp hp' h hf hv j le_rfl
  have ht : Real.sqrt m / ((j:ℝ)+1) < u/v - sharp m p ^ p := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hg] at hj
    linarith
  linarith

def ratios (m : ℕ) (p : ℝ) : Set ℝ :=
  {z | ∃ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ), X.PosSemidef ∧ Y.PosSemidef ∧
    posTrace p (X-Y) ≤ ((m:ℝ)-1) ^ (p-1) * negTrace p (X-Y) ∧
    0 < spectralSum (fun x => x ^ p) Y ∧
    z = fidelityPower p X Y / spectralSum (fun x => x ^ p) Y}

theorem feasible_iff (hm : 2 ≤ m) (hp : 1 < p) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Feasible m p (pos Q) (neg Q) ↔
      posTrace p Q ≤ ((m:ℝ)-1) ^ (p-1) * negTrace p Q := by
  have hp0 := zero_lt_one.trans hp
  have hb : (0:ℝ) < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hm)
  rw [Feasible, mass_expand p (show 0 < m-1 by omega), mass_pos_eq hp0, mass_neg_eq hp0,
    Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one, ← neg_sub (p:ℝ) 1, Real.rpow_neg hb.le]
  exact inv_mul_le_iff₀ (Real.rpow_pos_of_pos hb _)

theorem mem_ratios (hm : 2 ≤ m) (hp : 1 < p)
    (h : Model p n P N u v) (hf : Feasible m p P N) (hv : 0 < v) :
    u/v ∈ ratios m p := by
  obtain ⟨k,_,X,Y,hx,hy,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨k,X,Y,hx,hy,(feasible_iff hm hp _).mp hf,hv,rfl⟩

theorem fixed_mem (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (hn : 1 ≤ n) :
    fixed m n p ^ p ∈ ratios m p := by
  obtain ⟨A,hd,he⟩ := normalized_fixed (show 1 ≤ m by omega) hn hp.le hp'.le
  obtain ⟨_,_,h,hf⟩ := from_tuple hm hp A
  rw [hd, he, Real.one_rpow] at h
  simpa only [div_one] using mem_ratios hm hp h hf zero_lt_one

theorem least_bound (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    {c : ℝ} (hc : ∀ n : ℕ, 1 ≤ n → fixed m n p ^ p ≤ c) : sharp m p ^ p ≤ c := by
  have hm' : 1 ≤ m := by omega
  have ht := (fixed_uniform hm').tendsto_at (show p ∈ Icc (1:ℝ) 2 from ⟨hp.le,hp'.le⟩)
  have hpos := zero_lt_one.trans hp
  have ht' : Tendsto (fun n => fixed m n p ^ p) atTop (𝓝 (sharp m p ^ p)) :=
    (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.comp ht
  exact le_of_tendsto ht' (by filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn using hc n hn)

theorem pair_isLUB (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    IsLUB (ratios m p) (sharp m p ^ p) := by
  constructor
  · rintro _ ⟨n,X,Y,hx,hy,hg,hv,rfl⟩
    exact pair_bound hm hp hp' (model_of_pair p X Y hx hy) ((feasible_iff hm hp _).mpr hg) hv
  · intro c hc
    exact least_bound hm hp hp' (fun n hn => hc (fixed_mem hm hp hp' hn))

/-- The positive-pair reduction, without a matrix-order hypothesis. -/
theorem reduction (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    sharp m p ^ p = sSup (ratios m p) :=
  ((pair_isLUB hm hp hp').csSup_eq ⟨_, fixed_mem hm hp hp' (n:=1) le_rfl⟩).symm

end Lee.Pair

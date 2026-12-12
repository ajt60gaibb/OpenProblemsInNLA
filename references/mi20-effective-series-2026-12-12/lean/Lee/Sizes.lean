import Lee.Basic
import Lee.PowerMean

/-!
# Explicit paper parameters and reduction to finite witnesses

The index starts at zero. Dropping index zero gives the one-based series.
All dimensions are natural numbers. The proof avoids evaluating the large powers.
-/

set_option autoImplicit false
noncomputable section

namespace Lee.Paper

def K (m : ℕ) : ℝ := 9 * (m : ℝ)

def nu (m j : ℕ) : ℝ := gridTol j / (K m * (1 + 2 * K m))

def bandwidth (m j : ℕ) : ℕ := ⌈200 / Real.sqrt (nu m j)⌉₊

def tau (m j : ℕ) : ℝ := ((2 : ℝ) ^ (4 * bandwidth m j))⁻¹ * nu m j / 2

def pencilParameter (m j : ℕ) : ℕ := ⌈((10 : ℝ)^8 / tau m j)^2⌉₊

def order (m j : ℕ) : ℕ := 4 * (10^6 * pencilParameter m j)^1000000

def mesh (m j : ℕ) : ℕ := ⌈64 * (order m j : ℝ)^2 / nu m j⌉₊

def power (m j : ℕ) : ℕ := gridPower (K m) (order m j) (mesh m j) j

variable {m : ℕ} {p : ℝ}

theorem K_pos (hm : 2 ≤ m) : 0 < K m := by
  have hm' : 0 < m := by omega
  unfold K
  positivity

theorem nu_pos (hm : 2 ≤ m) (j : ℕ) : 0 < nu m j := by
  have := K_pos hm
  have := gridTol_pos j
  unfold nu
  positivity

theorem bandwidth_pos (hm : 2 ≤ m) (j : ℕ) : 0 < bandwidth m j := by
  have := nu_pos hm j
  exact Nat.ceil_pos.mpr (by positivity)

theorem tau_pos (hm : 2 ≤ m) (j : ℕ) : 0 < tau m j := by
  have := nu_pos hm j
  unfold tau
  positivity

theorem pencilParameter_pos (hm : 2 ≤ m) (j : ℕ) : 0 < pencilParameter m j := by
  have := tau_pos hm j
  exact Nat.ceil_pos.mpr (by positivity)

private theorem order_expr_pos {x : ℕ} (hx : 0 < x) (q : ℕ) :
    0 < 4 * (10^6 * x)^q :=
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) hx))

theorem order_pos (hm : 2 ≤ m) (j : ℕ) : 0 < order m j :=
  order_expr_pos (pencilParameter_pos hm j) 1000000

theorem mesh_pos (hm : 2 ≤ m) (j : ℕ) : 0 < mesh m j := by
  have := order_pos hm j
  have := nu_pos hm j
  exact Nat.ceil_pos.mpr (by positivity)

theorem power_ne_zero (hm : 2 ≤ m) (j : ℕ) : power m j ≠ 0 :=
  gridPower_ne_zero (K_pos hm) (order_pos hm j) (mesh m j) j

theorem power_size {α : Type*} {s : Finset α} (hm : 2 ≤ m) (j : ℕ)
    (hs : s.Nonempty)
    (hcard : s.card ≤ (2 * mesh m j + 1) ^ (order m j * (order m j + 1))) :
    K m * Real.log s.card ≤ (power m j : ℝ) * gridTol j :=
  gridPower_size (K_pos hm).le hs hcard j

/-- Only the existing finite-dimensional Hadamard bound is needed for this estimate. -/
theorem sharp_pow_le_K (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    sharp m p ^ p ≤ K m := by
  have hm₁ : 1 ≤ m := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let c := (1 + Real.sqrt (m : ℝ)) / 2
  have hc : 1 ≤ c := by
    unfold c
    linarith [Real.one_le_sqrt.mpr hm']
  have hu : sharp m p ≤ c ^ (1 - 1 / p) :=
    sharp_le (Real.rpow_nonneg (zero_le_one.trans hc) _)
      (fun A => NLA.MI20.mi20_global_hadamard_bound hm₁ hp hp' A)
  have hroot : Real.sqrt (m : ℝ) ≤ m :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hm', by nlinarith⟩
  calc
    _ ≤ (c ^ (1 - 1 / p)) ^ p :=
      Real.rpow_le_rpow (sharp_nonneg hm₁ hp hp') hu hp₀.le
    _ = c ^ (p - 1) := by
      rw [← Real.rpow_mul (zero_le_one.trans hc), sub_mul, one_mul, div_mul_cancel₀ _ hp₀.ne']
    _ ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
    _ ≤ K m := by
      rw [Real.rpow_one]
      unfold c K
      linarith

/-- Reduction of the paper's effective series to its two finite-grid estimates.
The upper bound is for every sample. The lower bound needs just one witness per level. -/
theorem reduction (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    {α : ℕ → Type*} (s : ∀ j, Finset (α j)) (R : ∀ j, α j → ℝ)
    (hcard : ∀ j, (s j).card ≤ (2 * mesh m j + 1) ^ (order m j * (order m j + 1)))
    (hupper : ∀ j, ∀ x ∈ s j, 0 ≤ R j x ∧ R j x ≤ sharp m p ^ p)
    (hlower : ∀ j, ∃ x ∈ s j, sharp m p ^ p - R j x ≤ 2 * gridTol j) :
    let u := fun j => gridMoment (s j) (R j) (power m j)
    (∀ j, 0 ≤ sharp m p ^ p - u j ∧ sharp m p ^ p - u j ≤ 3 * gridTol j) ∧
    HasSum (fun j => u (j+1) - u j) (sharp m p ^ p - u 0) ∧
    Summable (fun j => |u (j+1) - u j|) ∧
    sharp m p = (u 0 + ∑' j, (u (j+1) - u j)) ^ (1 / p) := by
  obtain ⟨he, hsum, habs⟩ :=
    gridPower_series s R (order m) (mesh m) (sharp_pow_le_K hm hp hp') (K_pos hm)
      (order_pos hm) hcard hupper hlower
  refine ⟨he, hsum, habs, ?_⟩
  dsimp only [power]
  rw [hsum.tsum_eq, add_sub_cancel, one_div, Real.rpow_rpow_inv
    (sharp_nonneg (by omega) hp hp') (show p ≠ 0 from (zero_lt_one.trans hp).ne')]

end Lee.Paper

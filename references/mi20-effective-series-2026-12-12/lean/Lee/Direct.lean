import Lee.DirectBase
import Lee.Normalized
import Lee.Compare
import Lee.Triangle
import Lee.Kato
import Lee.Round

/-!
Quantitative approximation of a sharp fixed-order constant by a single finite
sum. A normalized maximizer can be rounded entrywise. We estimate the
numerator and denominator separately, without needing a positive lower bound
on the denominator of the rounded tuple.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Direct
open NLA.MI20
variable {m n : ℕ} {p : ℝ}

theorem sum_error (hp : 1 < p) (hp' : p < 2) (A B : Tuple m n)
    {δ : ℝ} (hd : ∀ i, schattenNorm 2 (A i - B i) ≤ δ) :
    num p A ≤ num p B + (m:ℝ) * n * δ := by
  have he (i : Fin m) : schattenNorm p (A i - B i) ≤ (n:ℝ) * δ :=
    (schatten_le_dim_hs hp.le hp'.le _).trans
      (mul_le_mul_of_nonneg_left (hd i) (Nat.cast_nonneg _))
  have hs : (∑ i, schattenNorm p (A i - B i)) ≤ (m:ℝ) * n * δ := by
    simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  have ht := schatten_triangle hp (∑ i, B i) (∑ i, (A i - B i))
  have hh := ht.trans (add_le_add_right ((schatten_sum_le hp (fun i => A i - B i)).trans hs) _)
  rw [Finset.sum_sub_distrib, add_sub_cancel] at hh
  exact hh

theorem rounded_loss (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) (A B : Tuple m n)
    (ha : den p A = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i, schattenNorm 2 (A i - B i) ≤ δ) :
    num p A - ratio p B ≤ (m:ℝ) * n * δ * (1 + 2 * m) := by
  have hnum := sum_error hp hp' A B hd
  have hden : den p B ≤ 1 + (m:ℝ) * n * (2 * δ) := by
    rw [← ha]
    apply sum_error hp hp' (fun i => matrixAbs (B i)) (fun i => matrixAbs (A i))
    intro i
    have hh := abs_diff_hs (B i) (A i)
    have he : schattenNorm 2 (B i - A i) = schattenNorm 2 (A i - B i) := by
      have hs : schattenNorm 2 (B i - A i) ^ 2 = schattenNorm 2 (A i - B i) ^ 2 := by
        rw [schattenNorm_two_sq, schattenNorm_two_sq, ← neg_sub (A i) (B i),
          Matrix.conjTranspose_neg, neg_mul_neg]
      exact (sq_eq_sq₀ (Internal.schattenNorm_nonneg _ _) (Internal.schattenNorm_nonneg _ _)).mp hs
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hd i) (by norm_num))
  have hratio : num p B ≤ ratio p B * den p B := by
    rcases (den_nonneg p B).eq_or_lt with hz | hz
    · simpa only [← hz, mul_zero] using sharp_bound hm hp hp' B
    · exact le_of_eq (div_mul_cancel₀ _ hz.ne').symm
  have hb := (ratio_le_sharp hm hp hp' B).trans (sharp_le_m hm hp hp')
  have h₁ := hratio.trans (mul_le_mul_of_nonneg_left hden (ratio_nonneg p B))
  have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ (m:ℝ)*n*(2*δ) by positivity)
  linarith

/-- This finite-grid witness is unconditional at every specified order. -/
theorem witness (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 < p) (hp' : p < 2) (j : ℕ) :
    ∃ B ∈ grid (mesh m n j) m n, fixed m n p - ratio p B ≤ gridTol j := by
  obtain ⟨A, hd, he⟩ := normalized_fixed hm hn hp.le hp'.le
  have hhs (i : Fin m) : schattenNorm 2 (A i) ≤ 1 :=
    (summand_hs A i).trans ((hs_le_schatten hp.le hp'.le _).trans hd.le)
  obtain ⟨B,hB,h⟩ := round_hs (mesh_pos hm hn j) A hhs
  refine ⟨B,hB,?_⟩
  rw [← he]
  exact (rounded_loss hm hp hp' A B hd (by positivity) h).trans (mesh_loss hm hn j)

theorem fixed_le_sharp (hm : 1 ≤ m) (hp : 1 < p) (hp' : p < 2) (n : ℕ) :
    fixed m n p ≤ sharp m p := by
  rw [fixed_eq_sharpThrough m n (zero_lt_one.trans hp).ne']
  exact sharpThrough_le_sharp hm hp.le hp'.le n

/-- A fully explicit truncation bound at every order and every accuracy index.
The formula for the finite sum depends on m, n, p and j only. -/
theorem fixed_error (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 < p) (hp' : p < 2) (j : ℕ) :
    0 ≤ fixed m n p - term m n p j ∧ fixed m n p - term m n p j ≤ 3 * gridTol j := by
  refine grid_error _ _ _ ((fixed_le_sharp hm hp hp' n).trans (sharp_le_m hm hp hp'))
    (power_ne hm hn j) (size m n j)
    (fun A _ => ⟨ratio_nonneg p A, ratio_le_fixed hm hp.le hp'.le A⟩) ?_
  obtain ⟨A,ha,h⟩ := witness hm hn hp hp' j
  exact ⟨A,ha,by linarith [gridTol_pos j]⟩

theorem fixed_formula (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 < p) (hp' : p < 2) :
    let u := term m n p
    Summable (fun j => |u (j+1) - u j|) ∧
    fixed m n p = u 0 + ∑' j, (u (j+1) - u j) := by
  have h := fixed_error hm hn hp hp'
  exact ⟨absolute_summability_of_error h, by
    rw [(sums_of_error h).tsum_eq, add_sub_cancel]⟩

/-- The gap to the unrestricted sharp constant separates into an unknown
order error and a proved, explicit sampling error. -/
theorem split_error (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 < p) (hp' : p < 2) (j : ℕ) :
    sharp m p - fixed m n p ≤ sharp m p - term m n p j ∧
    sharp m p - term m n p j ≤ sharp m p - fixed m n p + 3 * gridTol j := by
  obtain ⟨hl,hu⟩ := fixed_error hm hn hp hp' j
  constructor <;> linarith

end Lee.Direct

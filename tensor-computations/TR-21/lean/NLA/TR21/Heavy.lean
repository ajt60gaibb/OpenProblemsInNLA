import NLA.TR21.Fiber

/-! The fibre bound for large summands in the direct dyadic proof. -/

open scoped BigOperators
open Finset

namespace NLA.Statements.TR21

variable {r : ℕ} {n : Fin r → ℕ}

def coordinateProduct (x : ModeVectors n) (i : TensorIndex r n) : ℝ :=
  ∏ j, x j (i j)

def coordinateProductExcept (x : ModeVectors n) (j : Fin r)
    (b : FiberIndex n j) : ℝ :=
  ∏ k : {k : Fin r // k ≠ j}, x k (b k)

theorem coordinateProduct_split (x : ModeVectors n) (i : TensorIndex r n) (j : Fin r) :
    coordinateProduct x i = coordinateProductExcept x j (fun k ↦ i k) * x j (i j) := by
  classical
  unfold coordinateProduct coordinateProductExcept
  rw [← prod_erase_mul _ _ (mem_univ j)]
  congr 1
  exact prod_subtype _ (by simp) _

theorem sum_coordinateProduct_sq (x : ModeVectors n) :
    ∑ i : TensorIndex r n, coordinateProduct x i ^ 2 = ∏ j, ∑ a, (x j a) ^ 2 := by
  classical
  simp_rw [coordinateProduct, ← prod_pow]
  exact Fintype.prod_sum (fun j a ↦ (x j a) ^ 2) |>.symm

theorem sum_coordinateProductExcept_sq_le_one {x : ModeVectors n} (hx : BallVectors x)
    (j : Fin r) : ∑ b : FiberIndex n j, coordinateProductExcept x j b ^ 2 ≤ 1 := by
  classical
  simp_rw [coordinateProductExcept, ← prod_pow]
  rw [← Fintype.prod_sum (κ := fun k : {k : Fin r // k ≠ j} ↦ Fin (n k))
    (fun k a ↦ (x k a) ^ 2)]
  exact prod_le_one (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (fun k _ ↦ hx k)

/-- The light part of a scaled summand uses the smallest coordinate square as cutoff. -/
noncomputable def lightEntry (t : Tensor r n) (x : ModeVectors n) (s : ℝ)
    (i : TensorIndex r n) : ℝ := by
  classical
  exact if ∀ j, |t i * coordinateProduct x i / s| ≤ (x j (i j)) ^ 2
    then t i * coordinateProduct x i / s else 0

theorem sum_sq_mul_coordinateProductExcept_le {t : Tensor r n} {x : ModeVectors n}
    (hn : ∀ j, 0 < n j) (hx : BallVectors x) (j : Fin r) :
    ∑ i : TensorIndex r n, (t i) ^ 2 * coordinateProductExcept x j (fun k ↦ i k) ^ 2
      ≤ FiberMaximum t j ^ 2 := by
  classical
  rw [sum_tensorIndex_eq_sum_fiber j]
  calc
    _ = ∑ b : FiberIndex n j, (∑ a : Fin (n j), (t (fiberEntry j b a)) ^ 2) *
          coordinateProductExcept x j b ^ 2 := by
        apply sum_congr rfl
        intro b _
        rw [sum_mul]
        apply sum_congr rfl
        intro a _
        have hidx : (fun k : {k : Fin r // k ≠ j} ↦ fiberEntry j b a k) = b :=
          funext fun k ↦ fiberEntry_other j b a k k.property
        rw [hidx]
    _ ≤ ∑ b : FiberIndex n j, FiberMaximum t j ^ 2 * coordinateProductExcept x j b ^ 2 := by
        apply sum_le_sum
        intro b _
        have hidx (a : Fin (n j)) :
            fiberEntry j b a = Function.update (fiberEntry j b ⟨0, hn j⟩) j a := by
          rw [← fiberEntry_update]
          congr 1
          funext k
          exact (fiberEntry_other j b _ k k.property).symm
        have hsq := pow_le_pow_left₀ (fiberNorm_nonneg t j (fiberEntry j b ⟨0, hn j⟩))
          (fiberNorm_le_fiberMaximum t j (fiberEntry j b ⟨0, hn j⟩)) 2
        unfold FiberNorm at hsq
        rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
        have hsum : (∑ a, (t (fiberEntry j b a)) ^ 2) =
            ∑ a, (t (Function.update (fiberEntry j b ⟨0, hn j⟩) j a)) ^ 2 :=
          sum_congr rfl fun a _ ↦ congrArg (fun i ↦ (t i) ^ 2) (hidx a)
        rw [hsum]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (sum_coordinateProductExcept_sq_le_one hx j)

/-- Scaled summands exceeding some coordinate square cost at most the sum of
the squared mode maxima divided by the squared scale. -/
theorem sum_heavy_le {t : Tensor r n} {x : ModeVectors n} {s : ℝ}
    (hn : ∀ j, 0 < n j) (hx : BallVectors x) (hs : 0 < s) :
    ∑ i : TensorIndex r n, |t i * coordinateProduct x i / s - lightEntry t x s i|
      ≤ (∑ j, (FiberMaximum t j) ^ 2) / s ^ 2 := by
  classical
  calc
    _ ≤ ∑ i : TensorIndex r n, ∑ j : Fin r,
        (t i) ^ 2 * coordinateProductExcept x j (fun k ↦ i k) ^ 2 / s ^ 2 := by
      apply sum_le_sum
      intro i _
      by_cases h : ∀ j, |t i * coordinateProduct x i / s| ≤ (x j (i j)) ^ 2
      · simp only [lightEntry, if_pos h, sub_self, abs_zero]
        exact sum_nonneg fun _ _ ↦ by positivity
      · simp only [lightEntry, if_neg h, sub_zero]
        obtain ⟨j, hj⟩ := not_forall.mp h
        refine le_trans ?_ (single_le_sum (fun k _ ↦ by positivity) (mem_univ j))
        rw [coordinateProduct_split x i j, abs_div, abs_mul, abs_mul, abs_of_pos hs] at hj ⊢
        let A := |t i| * |coordinateProductExcept x j fun k ↦ i k| / s
        let B := |x j (i j)|
        have hA : 0 ≤ A := by dsimp [A]; positivity
        have hB : 0 ≤ B := abs_nonneg _
        have hsplit :
            |t i| * (|coordinateProductExcept x j fun k ↦ i k| * |x j (i j)|) / s
              = A * B := by dsimp [A, B]; ring
        have hB2 : (x j (i j)) ^ 2 = B ^ 2 := (sq_abs _).symm
        rw [hsplit, hB2, not_le] at hj
        rw [hsplit]
        have hBA : B ≤ A := by
          by_contra! h'
          exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h'.le hB)) (by simpa [pow_two] using hj)
        have hA2 : A ^ 2 = (t i) ^ 2 * coordinateProductExcept x j (fun k ↦ i k) ^ 2 / s ^ 2 := by
          simp [A, div_pow, mul_pow, sq_abs]
        rw [← hA2, pow_two]
        exact mul_le_mul_of_nonneg_left hBA hA
    _ = ∑ j : Fin r, (∑ i : TensorIndex r n,
        (t i) ^ 2 * coordinateProductExcept x j (fun k ↦ i k) ^ 2) / s ^ 2 := by
      rw [sum_comm]
      simp_rw [sum_div]
    _ ≤ _ := by
      rw [sum_div]
      exact sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right
        (sum_sq_mul_coordinateProductExcept_le hn hx j) (sq_nonneg _)

end NLA.Statements.TR21

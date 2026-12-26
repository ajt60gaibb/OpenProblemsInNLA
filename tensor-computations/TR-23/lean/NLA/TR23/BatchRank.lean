import NLA.TR23.ThreeRank

namespace NLA.TR23.ThreeRank

open Filter
open scoped BigOperators Topology

noncomputable section

/-- The direct sum of `copies` identical tensors, with an explicit copy label in each mode. -/
def batched {A : Type*} (T : Tensor3 A) (copies : ℕ) : Tensor3 (Fin copies × A) :=
  fun x y z ↦ diagonal (Fin copies) x.1 y.1 z.1 * T x.2 y.2 z.2

/-- A batch decomposition contracts with any three arrays of coefficients in its copy index. -/
private theorem rank_batch_contraction {A W : Type*} {T : Tensor3 A} {copies cost : ℕ}
    (h : RankLE (batched T copies) cost) (head : W → A)
    (u v w : W → Fin copies → ℂ) :
    RankLE (fun x y z ↦ T (head x) (head y) (head z) * ∑ i, u x i * v y i * w z i) cost := by
  classical
  obtain ⟨a, b, c, he⟩ := h
  let aa (l : Fin cost) (x : W) := ∑ i, a l (i, head x) * u x i
  let bb (l : Fin cost) (y : W) := ∑ j, b l (j, head y) * v y j
  let cc (l : Fin cost) (z : W) := ∑ k, c l (k, head z) * w z k
  refine ⟨aa, bb, cc, fun x y z ↦ ?_⟩
  let f (l : Fin cost) (i j k : Fin copies) :=
    (a l (i, head x) * b l (j, head y) * c l (k, head z)) * (u x i * v y j * w z k)
  have hcollapse : T (head x) (head y) (head z) * (∑ i, u x i * v y i * w z i) =
      ∑ i, ∑ j, ∑ k, batched T copies (i, head x) (j, head y) (k, head z) *
        (u x i * v y j * w z k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [batched, diagonal]
      · intro k _ hk
        simp [batched, diagonal, Ne.symm hk]
      · simp
    · intro j _ hj
      simp [batched, diagonal, Ne.symm hj]
    · simp
  calc
    _ = ∑ i, ∑ j, ∑ k, batched T copies (i, head x) (j, head y) (k, head z) *
        (u x i * v y j * w z k) := hcollapse
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f l i j k := by
      simp only [f, ← Finset.sum_mul, ← he]
    _ = ∑ l, ∑ i, ∑ j, ∑ k, f l i j k := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin copies)))
        (t := (Finset.univ : Finset (Fin cost)))]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      symm
      dsimp only [aa, bb, cc]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum (s := Finset.univ) (f := fun j ↦ b l (j, head y) * v y j)
        (a l (i, head x) * u x i), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [f]
      ring

private theorem sum_pad {r s : ℕ} (hle : r ≤ s) (f : Fin r → ℂ) :
    (∑ j : Fin s, if hj : j.val < r then f ⟨j.val, hj⟩ else 0) = ∑ j : Fin r, f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Fin.sum_univ_add]
  simp [Fin.castAdd]

private def batchCount (r copies : ℕ) : ℕ := ⌈(r : ℝ) / copies⌉₊

private theorem le_batch_capacity (r : ℕ) {copies : ℕ} (hcopies : 0 < copies) :
    r ≤ batchCount r copies * copies := by
  have h := Nat.le_ceil ((r : ℝ) / copies)
  have hpos : 0 < (copies : ℝ) := Nat.cast_pos.mpr hcopies
  exact_mod_cast (div_le_iff₀ hpos).mp h

/-- Group the previous rank terms into batches. Each batch costs only one copy
of the decomposition of the simultaneous tensor. -/
private theorem power_succ_batch {A : Type*} {T : Tensor3 A} {copies cost N r : ℕ}
    (h : RankLE (batched T copies) cost) (hcopies : 0 < copies) (hr : RankLE (power T N) r) :
    RankLE (power T (N + 1)) (cost * batchCount r copies) := by
  classical
  obtain ⟨a, b, c, he⟩ := hr
  let m := batchCount r copies
  let W := Fin (N + 1) → A
  let hd (x : W) := x 0
  let tail (x : W) : Fin N → A := fun i ↦ x i.succ
  let e : Fin m × Fin copies ≃ Fin (m * copies) := finProdFinEquiv
  let pad (f : Fin r → (Fin N → A) → ℂ) (j : Fin (m * copies)) (x : W) :=
    if hj : j.val < r then f ⟨j.val, hj⟩ (tail x) else 0
  let block (p : Fin m) : Tensor3 W := fun x y z ↦ T (hd x) (hd y) (hd z) *
    ∑ i, pad a (e (p, i)) x * pad b (e (p, i)) y * pad c (e (p, i)) z
  have hblock (p : Fin m) : RankLE (block p) cost :=
    rank_batch_contraction h hd (fun x i ↦ pad a (e (p, i)) x)
      (fun y i ↦ pad b (e (p, i)) y) (fun z i ↦ pad c (e (p, i)) z)
  have hsum := rank_of_scaled_sum hblock (fun _ ↦ (1 : ℂ))
  have hsums : (fun x y z ↦ ∑ p : Fin m, (1 : ℂ) * block p x y z) = power T (N + 1) := by
    funext x y z
    simp only [one_mul, block, ← Finset.mul_sum]
    rw [← Fintype.sum_prod_type (f := fun p : Fin m × Fin copies ↦
      pad a (e p) x * pad b (e p) y * pad c (e p) z)]
    rw [e.sum_comp (fun j ↦ pad a j x * pad b j y * pad c j z)]
    have hpad (j : Fin (m * copies)) : pad a j x * pad b j y * pad c j z =
        if hj : j.val < r then a ⟨j.val, hj⟩ (tail x) * b ⟨j.val, hj⟩ (tail y) *
          c ⟨j.val, hj⟩ (tail z) else 0 := by
      by_cases hj : j.val < r <;> simp [pad, hj]
    simp_rw [hpad]
    rw [sum_pad (le_batch_capacity r hcopies) (fun j ↦ a j (tail x) * b j (tail y) * c j (tail z)),
      ← he]
    simp only [power, Fin.prod_univ_succ, hd, tail]
  simpa only [hsums, Fintype.card_fin, m, Nat.mul_comm] using hsum

private def batchSequence (copies cost : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => cost * batchCount (batchSequence copies cost n) copies

private theorem rankLE_batchSequence {A : Type*} {T : Tensor3 A} {copies cost : ℕ}
    (h : RankLE (batched T copies) cost) (hcopies : 0 < copies) (N : ℕ) :
    RankLE (power T N) (batchSequence copies cost N) := by
  induction N with
  | zero =>
    change RankLE (power T 0) 1
    exact ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun x y z ↦ by
      simp only [power, Fin.prod_univ_zero, Fin.sum_univ_one, one_mul]⟩
  | succ N ih => exact power_succ_batch h hcopies ih

private theorem batchSequence_le_geom {copies cost : ℕ} (hcopies : 0 < copies) {s : ℝ}
    (hs1 : 1 < s) (hsr : (cost : ℝ) / copies < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (batchSequence copies cost n : ℝ) ≤ C * s ^ n := by
  let a := (cost : ℝ) / copies
  let C := 1 + (cost : ℝ) / (s - a)
  have ha : 0 ≤ a := by positivity
  have hgap : 0 < s - a := sub_pos.mpr hsr
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (div_nonneg (by positivity) hgap.le)
  have hC : 0 < C := zero_lt_one.trans_le hC1
  have hCgap : (cost : ℝ) ≤ (s - a) * C := by
    have hm : (s - a) * ((cost : ℝ) / (s - a)) = (cost : ℝ) := by
      field_simp [hgap.ne']
    dsimp [C]
    rw [mul_add, mul_one, hm]
    linarith
  refine ⟨C, hC, fun n ↦ ?_⟩
  induction n with
  | zero => simpa [batchSequence] using hC1
  | succ n ih =>
    let q := batchSequence copies cost n
    have hq : (q : ℝ) ≤ C * s ^ n := ih
    have hceil : (batchCount q copies : ℝ) ≤ (q : ℝ) / copies + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (q : ℝ) / copies)).le
    have hsN : 1 ≤ s ^ n := one_le_pow₀ hs1.le
    change (cost * batchCount q copies : ℕ) ≤ C * s ^ (n + 1)
    push_cast
    calc
      _ ≤ (cost : ℝ) * ((q : ℝ) / copies + 1) := mul_le_mul_of_nonneg_left hceil (by positivity)
      _ = a * (q : ℝ) + cost := by dsimp [a]; ring
      _ ≤ a * (C * s ^ n) + (s - a) * (C * s ^ n) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hq ha)
        calc
          (cost : ℝ) ≤ (s - a) * C := hCgap
          _ ≤ (s - a) * C * s ^ n := le_mul_of_one_le_right (by positivity) hsN
          _ = _ := by ring
      _ = C * s ^ (n + 1) := by rw [pow_succ]; ring

/-- Batching a fixed tensor divides its exponential rank cost by the number of copies. -/
theorem eventually_power_rank_of_batch {A : Type*} {T : Tensor3 A} {copies cost : ℕ}
    (h : RankLE (batched T copies) cost) (hcopies : 0 < copies) {ρ : ℝ}
    (hρ1 : 1 < ρ) (hρr : (cost : ℝ) / copies < ρ) :
    ∀ᶠ N : ℕ in atTop, ∃ r, RankLE (power T N) r ∧ (r : ℝ) ≤ ρ ^ N := by
  let a := max 1 ((cost : ℝ) / copies)
  let s := (a + ρ) / 2
  have h₁ : 1 ≤ a := le_max_left _ _
  have hr : (cost : ℝ) / copies ≤ a := le_max_right _ _
  have ha : a < ρ := max_lt hρ1 hρr
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hsr : (cost : ℝ) / copies < s := by dsimp [s]; linarith
  have hsρ : s < ρ := by dsimp [s]; linarith
  obtain ⟨C, _hC, hbound⟩ := batchSequence_le_geom hcopies hs1 hsr
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hratio : 1 < ρ / s := (lt_div_iff₀ hs0).2 (by simpa using hsρ)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hratio).eventually_ge_atTop C] with N hN
  refine ⟨batchSequence copies cost N, rankLE_batchSequence h hcopies N, (hbound N).trans ?_⟩
  have hsN : 0 ≤ s ^ N := pow_nonneg hs0.le _
  calc
    _ ≤ (ρ / s) ^ N * s ^ N := mul_le_mul_of_nonneg_right hN hsN
    _ = ρ ^ N := by rw [← mul_pow, div_mul_cancel₀ _ hs0.ne']

end

end NLA.TR23.ThreeRank

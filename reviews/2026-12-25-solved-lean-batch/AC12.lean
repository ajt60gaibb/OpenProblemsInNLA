import Mathlib

open scoped BigOperators
open Finset

namespace AC12

/-- Permanent by inclusion-exclusion over columns omitted by a selection. -/
def omittedSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ s ∈ (univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ s.card * ∏ i : Fin n, ∑ j : Fin n, if j ∈ s then 0 else A j i

theorem omittedSum_eq_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    omittedSum A = A.permanent := by
  classical
  unfold omittedSum Matrix.permanent
  simp_rw [Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  let weight (f : Fin n → Fin n) := ∏ i, A (f i) i
  let free (f : Fin n → Fin n) := (univ : Finset (Fin n)).filter fun j => j ∉ Set.range f
  have swap (f : Fin n → Fin n) :
      (∑ s ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ s.card * ∏ i : Fin n, if f i ∈ s then 0 else A (f i) i)
      = if Function.Surjective f then weight f else 0 := by
    have val (s : Finset (Fin n)) :
        (∏ i : Fin n, if f i ∈ s then 0 else A (f i) i) =
        if s ⊆ free f then weight f else 0 := by
      by_cases h : s ⊆ free f
      · rw [ite_eq_left h]
        apply prod_congr rfl
        intro i hi
        have hf : f i ∉ s := by
          intro ha
          exact (mem_filter.mp (h ha)).2 ⟨i, rfl⟩
        rw [ite_eq_right hf]
      · rw [ite_eq_right h]
        obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp h
        have hr : j ∈ Set.range f := by
          by_contra hn
          exact hj' (mem_filter.mpr ⟨mem_univ _, hn⟩)
        obtain ⟨i, rfl⟩ := hr
        apply Finset.prod_eq_zero (mem_univ i)
        simp [hj]
    simp_rw [val, mul_ite, mul_zero]
    rw [← sum_filter]
    have filt :
        ((univ : Finset (Fin n)).powerset.filter fun s => s ⊆ free f) =
          (free f).powerset := by
      ext s
      simp [mem_powerset]
    rw [filt, ← sum_mul]
    by_cases hs : Function.Surjective f
    · have hf : free f = ∅ := by
        ext x
        simp [free, Set.mem_range, hs x]
      simp [hf, hs]
    · have hf : (free f).Nonempty := by
        obtain ⟨j, hj⟩ := not_forall.mp hs
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty hf]
      simp [hs]
  simp_rw [swap, ← sum_filter]
  apply Finset.sum_bij (fun f hf => Equiv.ofBijective f
    ⟨Finite.injective_iff_surjective.2 (mem_filter.mp hf).2, (mem_filter.mp hf).2⟩)
  · intro _ _
    exact mem_univ _
  · intro f g _ _ h
    exact congrArg (fun e : Equiv.Perm (Fin n) => (e : Fin n → Fin n)) h
  · intro e _
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, e.surjective⟩, Equiv.ext (fun _ => rfl)⟩
  · intro f hf
    rfl

/-- OpenBMB's order-eleven witness, with C the two-diagonal cyclic 4×4 block. -/
def witness : Matrix (Fin 11) (Fin 11) ℤ := fun i j =>
  if i = j ∨ (i.val < 4 ∧ j.val = (i.val + 1) % 4) then -1 else 1

theorem witness_sign (i j : Fin 11) : witness i j = -1 ∨ witness i j = 1 := by
  unfold witness
  split <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_permanent : witness.permanent = 2029568 := by
  rw [← omittedSum_eq_permanent]
  decide +kernel

def IsSign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, A i j = -1 ∨ A i j = 1

def IsTriangularPattern {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, j < i → A i j = 1

/-- Last-column scaling preserves the upper-triangular sign pattern
and absolute permanent and makes the bottom row all ones. -/
theorem normalize_last_row {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (ha : IsSign A) (ht : IsTriangularPattern A) :
    ∃ B, IsSign B ∧ IsTriangularPattern B ∧
      (∀ j, B (Fin.last n) j = 1) ∧ |B.permanent| = |A.permanent| := by
  classical
  let k := Fin.last n
  let c := A k k
  let B := A.updateCol k (c • fun i => A i k)
  have hc : c = -1 ∨ c = 1 := ha k k
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : j = k
    · subst j
      have hh : B i k = c * A i k := by simp [B]
      rw [hh]
      rcases hc with hc | hc <;> rcases ha i k with hi | hi <;> simp [hc, hi]
    · simpa [B, h] using ha i j
  · intro i j h
    have hn : j ≠ k := by
      intro he
      apply not_lt_of_ge (Fin.le_last i)
      change k < i
      simpa only [he] using h
    simpa [B, hn] using ht i j h
  · intro j
    by_cases h : j = k
    · subst j
      have hh : B k k = c * c := by simp [B, c]
      rw [hh]
      rcases hc with hc | hc <;> norm_num [hc]
    · have hj : j < k := lt_of_le_of_ne (Fin.le_last j) h
      simpa [B, h] using ht k j hj
  · have hperm : B.permanent = c * A.permanent := by
      change (A.updateCol k (c • fun i => A i k)).permanent = c * A.permanent
      rw [Matrix.permanent_updateCol_smul]
      have hcol : A.updateCol k (fun i => A i k) = A := by
        ext i j
        by_cases hj : j = k
        · subst j
          rw [Matrix.updateCol_self]
        · rw [Matrix.updateCol_ne hj]
      rw [hcol]
    rw [hperm, abs_mul]
    rcases hc with hc | hc <;> simp [hc]

#print axioms omittedSum_eq_permanent
#print axioms normalize_last_row
#print axioms witness_permanent

/-- Laplace expansion in the first column, expressed in the permanent convention. -/
theorem permanent_succ {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) :
    A.permanent = ∑ j, A j 0 * (A.submatrix j.succAbove Fin.succ).permanent := by
  classical
  unfold Matrix.permanent
  rw [← Equiv.Perm.decomposeFin'.symm.sum_comp (fun σ => ∏ i, A (σ i) i)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro σ hσ
  rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'_symm,
    Equiv.Perm.decomposeFin'Symm_zero]
  congr 1

#print axioms permanent_succ

/-- A signed sum takes the prescribed value exactly when the set of negative
sign choices gives the corresponding subset-sum identity. -/
theorem signed_sum_eq_target_iff {n : ℕ} (a : Fin n → ℤ) (P : ℤ) :
    (∃ signs : Fin n → Bool, (∑ i, if signs i then -a i else a i) = P) ↔
      ∃ S : Finset (Fin n), 2 * (∑ i ∈ S, a i) = (∑ i, a i) - P := by
  classical
  have hsplit (S : Finset (Fin n)) :
      (∑ i, if i ∈ S then -a i else a i) = (∑ i, a i) - 2 * ∑ i ∈ S, a i := by
    have hfilter : (∑ i ∈ S, 2 * a i) = ∑ i, if i ∈ S then 2 * a i else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [Finset.mul_sum, hfilter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i ∈ S
    · simp [h]; ring
    · simp [h]
  constructor
  · rintro ⟨signs, hs⟩
    let S := Finset.univ.filter (fun i => signs i = true)
    refine ⟨S, ?_⟩
    have hh (i : Fin n) : i ∈ S ↔ signs i = true := by simp [S]
    have hh' := hsplit S
    simp only [hh] at hh'
    linarith
  · rintro ⟨S, hS⟩
    refine ⟨fun i => decide (i ∈ S), ?_⟩
    simp only [decide_eq_true_eq]
    rw [hsplit]
    linarith

#print axioms signed_sum_eq_target_iff

end AC12

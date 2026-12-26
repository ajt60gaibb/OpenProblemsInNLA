import Mathlib
import TR28.LinearCount

/-! Exact finite survival counts for tight supports. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

/-- The average-free property interpreted in the finite field. -/
def FieldAverageFree {K : Type} [Field K] (L : ℕ) (B : Finset K) : Prop :=
  ∀ (x : Fin L → K) (y : K), (∀ i, x i ∈ B) → y ∈ B →
    (∑ i, x i) = (L : K) * y → ∀ i, x i = y

variable {K : Type} [Field K]

/-- (N) shared weights and (L=k-1) independent offsets. -/
abbrev HashSample (K : Type) (L N : ℕ) :=
  (Fin N → K) × (Fin L → K)

/-- An edge is tight when each of its columns sums to zero. -/
def Tight {L N : ℕ} (A : Fin (L + 1) → Fin N → K) : Prop := ∀ t, (∑ i, A i t) = 0

private def hashWord {L N : ℕ} (s : HashSample K L N) (i : Fin (L + 1)) (w : Fin N → K) : K :=
  Fin.lastCases (((∑ j, s.2 j) - ∑ t, w t * s.1 t) / (L : K))
    (fun j => s.2 j + ∑ t, w t * s.1 t) i

/-- The hash of the local word in one mode. -/
def hashAt {L N : ℕ} (s : HashSample K L N) (A : Fin (L + 1) → Fin N → K)
    (i : Fin (L + 1)) : K :=
  hashWord s i (A i)

@[simp] theorem hashAt_castSucc {L N : ℕ} (s : HashSample K L N)
    (A : Fin (L + 1) → Fin N → K) (i : Fin L) :
    hashAt s A i.castSucc = s.2 i + ∑ t, A i.castSucc t * s.1 t := by
  simp [hashAt, hashWord]

@[simp] theorem hashAt_last {L N : ℕ} (s : HashSample K L N) (A : Fin (L + 1) → Fin N → K) :
    hashAt s A (Fin.last L) = ((∑ i, s.2 i) - ∑ t, A (Fin.last L) t * s.1 t) / (L : K) := by
  simp [hashAt, hashWord]

theorem sum_hashAt {L N : ℕ} {s : HashSample K L N} {A : Fin (L + 1) → Fin N → K}
    (hL : (L : K) ≠ 0) (hA : Tight A) :
    (∑ i : Fin L, hashAt s A i.castSucc) = (L : K) * hashAt s A (Fin.last L) := by
  have hcol (t : Fin N) : (∑ i : Fin L, A i.castSucc t) = -A (Fin.last L) t := by
    have h := hA t
    rw [Fin.sum_univ_castSucc] at h
    exact eq_neg_of_add_eq_zero_left h
  simp only [hashAt_castSucc, hashAt_last, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hcol, neg_mul, Finset.sum_neg_distrib]
  rw [mul_div_cancel₀ _ hL]
  ring

private theorem survives_iff_common {L N : ℕ} {B : Finset K}
    {A : Fin (L + 1) → Fin N → K} {s : HashSample K L N}
    (hL : (L : K) ≠ 0) (hf : FieldAverageFree L B) (hA : Tight A) :
    (∀ i, hashAt s A i ∈ B) ↔
      hashAt s A (Fin.last L) ∈ B ∧ ∀ i, hashAt s A i = hashAt s A (Fin.last L) := by
  constructor
  · intro h
    have he := hf (fun i => hashAt s A i.castSucc) (hashAt s A (Fin.last L))
      (fun i => h i.castSucc) (h _) (sum_hashAt hL hA)
    exact ⟨h _, Fin.lastCases rfl he⟩
  · rintro ⟨h, he⟩ i
    rwa [he]

variable [Fintype K]

/-- All assignments for which the indicated edge survives. -/
def liveSamples {L N : ℕ} (B : Finset K) (A : Fin (L + 1) → Fin N → K) :
    Finset (HashSample K L N) := by
  classical
  exact Finset.univ.filter (fun s => ∀ i, hashAt s A i ∈ B)

theorem mem_liveSamples {L N : ℕ} {B : Finset K} {A : Fin (L + 1) → Fin N → K}
    {s : HashSample K L N} : s ∈ liveSamples B A ↔ ∀ i, hashAt s A i ∈ B := by
  classical
  simp [liveSamples]

private def restore {L N : ℕ} (A : Fin (L + 1) → Fin N → K) (b : K)
    (v : Fin N → K) : HashSample K L N :=
  (v, fun i => b - ∑ t, A i.castSucc t * v t)

omit [Fintype K] in
theorem hash_restore {L N : ℕ} {A : Fin (L + 1) → Fin N → K}
    (hL : (L : K) ≠ 0) (hA : Tight A) (b : K) (v : Fin N → K) (i : Fin (L + 1)) :
    hashAt (restore A b v) A i = b := by
  have hpre (j : Fin L) : hashAt (restore A b v) A j.castSucc = b := by simp [restore]
  refine Fin.lastCases ?_ hpre i
  have he := sum_hashAt (s := restore A b v) hL hA
  simp only [hpre, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  exact (mul_left_cancel₀ hL he).symm

omit [Fintype K] in
private theorem restore_sample {L N : ℕ} {A : Fin (L + 1) → Fin N → K}
    {s : HashSample K L N} {b : K} (h : ∀ i, hashAt s A i = b) :
    restore A b s.1 = s := by
  apply Prod.ext
  · rfl
  · funext i
    exact eq_sub_of_add_eq (by simpa only [hashAt_castSucc] using h i.castSucc) |>.symm

/-- The exact number of surviving assignments for one tight edge. -/
theorem liveSamples_card {L N : ℕ} {B : Finset K} {A : Fin (L + 1) → Fin N → K}
    (hL : (L : K) ≠ 0) (hf : FieldAverageFree L B) (hA : Tight A) :
    (liveSamples B A).card = B.card * Fintype.card K ^ N := by
  classical
  let e : liveSamples B A ≃ B × (Fin N → K) :=
    { toFun s := (⟨hashAt s.val A (Fin.last L), (mem_liveSamples.mp s.property) _⟩, s.val.1)
      invFun x := ⟨restore A x.1.val x.2, mem_liveSamples.mpr
        (fun i => by rw [hash_restore hL hA x.1.val x.2 i]; exact x.1.property)⟩
      left_inv s := Subtype.ext (restore_sample ((survives_iff_common hL hf hA).mp
        (mem_liveSamples.mp s.property)).2)
      right_inv x := Prod.ext (Subtype.ext (hash_restore hL hA _ _ _)) rfl }
  simpa using Fintype.card_congr e

/-- Linear constraints on the shared weights for a pair of tight edges. -/
def differenceMap {L N : ℕ} (A C : Fin (L + 1) → Fin N → K) : (Fin N → K) →ₗ[K] (Fin L → K) :=
  { toFun v i := ∑ t, (C i.castSucc t - A i.castSucc t) * v t
    map_add' v w := by ext i; simp [mul_add, Finset.sum_add_distrib]
    map_smul' c v := by
      ext i
      change (∑ t, (C i.castSucc t - A i.castSucc t) * (c * v t)) = c * ∑ t, (C i.castSucc t - A i.castSucc t) * v t
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring) }

omit [Fintype K] in
private theorem differenceMap_eq {L N : ℕ} (A C : Fin (L + 1) → Fin N → K)
    (s : HashSample K L N) (i : Fin L) :
    differenceMap A C s.1 i = hashAt s C i.castSucc - hashAt s A i.castSucc := by
  change (∑ t, (C i.castSucc t - A i.castSucc t) * s.1 t) = _
  simp [sub_mul, Finset.sum_sub_distrib]

/-- The same offsets work for two surviving edges exactly on the difference kernel. -/
theorem live_pair_card [DecidableEq K] {L N : ℕ} {B : Finset K} {A C : Fin (L + 1) → Fin N → K}
    (hL : (L : K) ≠ 0) (hf : FieldAverageFree L B) (hA : Tight A) (hC : Tight C)
    (hshare : ∃ i, A i = C i) :
    (liveSamples B A ∩ liveSamples B C).card = B.card *
      Fintype.card K ^ (N - Module.finrank K (LinearMap.range (differenceMap A C))) := by
  classical
  have hcar : ∀ s ∈ liveSamples B A ∩ liveSamples B C,
      (differenceMap A C) s.1 = 0 := by
    intro s hs
    obtain ⟨i, hi⟩ := hshare
    obtain ⟨ha, hc⟩ := Finset.mem_inter.mp hs
    have hfa := ((survives_iff_common hL hf hA).mp (mem_liveSamples.mp ha)).2
    have hfc := ((survives_iff_common hL hf hC).mp (mem_liveSamples.mp hc)).2
    have he : hashAt s A i = hashAt s C i := by simp only [hashAt, hi]
    have hlast : hashAt s A (Fin.last L) = hashAt s C (Fin.last L) :=
      (hfa i).symm.trans (he.trans (hfc i))
    funext j
    rw [differenceMap_eq, hfc, hfa, hlast, sub_self]
    rfl
  have hinv (b : B) (v : (differenceMap A C).ker) :
      restore A b.val v.val ∈ liveSamples B A ∩ liveSamples B C := by
    have ha (i : Fin (L + 1)) : hashAt (restore A b.val v.val) A i = b.val :=
      hash_restore hL hA _ _ i
    have hpre (i : Fin L) : hashAt (restore A b.val v.val) C i.castSucc = b.val := by
      have hz := congrFun (LinearMap.mem_ker.mp v.property) i
      change differenceMap A C (restore A b.val v.val).1 i = 0 at hz
      rwa [differenceMap_eq, ha, sub_eq_zero] at hz
    have hlast : hashAt (restore A b.val v.val) C (Fin.last L) = b.val := by
      have he := sum_hashAt (s := restore A b.val v.val) hL hC
      simp only [hpre, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
      exact (mul_left_cancel₀ hL he).symm
    refine Finset.mem_inter.mpr ⟨mem_liveSamples.mpr ?_, mem_liveSamples.mpr ?_⟩
    · intro i; rw [ha]; exact b.property
    · have hall (i : Fin (L + 1)) : hashAt (restore A b.val v.val) C i = b.val :=
        Fin.lastCases hlast hpre i
      intro i
      rw [hall]
      exact b.property
  let e : ↥(liveSamples B A ∩ liveSamples B C) ≃ B × (differenceMap A C).ker :=
    { toFun s := (⟨hashAt s.val A (Fin.last L), (mem_liveSamples.mp (Finset.mem_inter.mp s.property).1) _⟩,
        ⟨s.val.1, LinearMap.mem_ker.mpr (hcar s.val s.property)⟩)
      invFun x := ⟨restore A x.1.val x.2.val, hinv x.1 x.2⟩
      left_inv s := Subtype.ext (restore_sample ((survives_iff_common hL hf hA).mp
        (mem_liveSamples.mp (Finset.mem_inter.mp s.property).1)).2)
      right_inv x := Prod.ext (Subtype.ext (hash_restore hL hA _ _ _)) rfl }
  have hker : Fintype.card (differenceMap A C).ker =
      Fintype.card K ^ (N - Module.finrank K (LinearMap.range (differenceMap A C))) := by
    have hcard : (TR28.kernelSolutions (differenceMap A C)).card = Fintype.card (differenceMap A C).ker := by
      let f : TR28.kernelSolutions (differenceMap A C) ≃ (differenceMap A C).ker :=
        { toFun x := ⟨x.val, LinearMap.mem_ker.mpr (by simpa [TR28.kernelSolutions] using x.property)⟩
          invFun x := ⟨x.val, by simpa [TR28.kernelSolutions, LinearMap.mem_ker] using x.property⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      simpa only [Fintype.card_coe] using Fintype.card_congr f
    rw [← hcard]
    exact TR28.finite_field_kernel_count K N L (differenceMap A C)
  simpa only [Fintype.card_coe, Fintype.card_prod, hker] using Fintype.card_congr e

end NLA.TR28

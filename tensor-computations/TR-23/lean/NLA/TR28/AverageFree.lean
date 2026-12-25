import Mathlib

/-! No-carry encodings of a common Euclidean sphere. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

private def digitCode {D : ℕ} (b : ℕ) (v : Fin D → ℕ) : ℕ :=
  Nat.ofDigits b (List.ofFn v)

private theorem digitCode_eq_sum {D : ℕ} (b : ℕ) (v : Fin D → ℕ) :
    digitCode b v = ∑ i, v i * b ^ i.val := by
  induction D with
  | zero => simp [digitCode]
  | succ D ih =>
    rw [digitCode, List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
    have hz := ih (fun k : Fin D => v k.succ)
    simp only [digitCode, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hz ⊢
    simp_rw [← Nat.mul_assoc, ← Finset.sum_mul]
    rw [← hz, Nat.mul_comm]

private theorem digitCode_inj {D b : ℕ} (hb : 1 < b) {v w : Fin D → ℕ}
    (hv : ∀ i, v i < b) (hw : ∀ i, w i < b) (h : digitCode b v = digitCode b w) : v = w := by
  apply List.ofFn_injective
  apply Nat.ofDigits_inj_of_len_eq hb (by simp) _ _ h
  · exact List.forall_mem_ofFn_iff.mpr hv
  · exact List.forall_mem_ofFn_iff.mpr hw

private theorem digitCode_lt {D b : ℕ} (hb : 1 < b) {v : Fin D → ℕ}
    (hv : ∀ i, v i < b) : digitCode b v < b ^ D := by
  simpa only [digitCode, List.length_ofFn] using
    Nat.ofDigits_lt_base_pow_length hb (List.forall_mem_ofFn_iff.mpr hv)

private def squaredNorm {D m : ℕ} (v : Fin D → Fin m) : ℕ := ∑ i, (v i).val ^ 2

private theorem squaredNorm_le {D m : ℕ} (v : Fin D → Fin m) :
    squaredNorm v ≤ D * m ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin D, m ^ 2 := Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (v i).isLt.le 2)
    _ = _ := by simp

private def shell (D m r : ℕ) : Finset (Fin D → Fin m) :=
  Finset.univ.filter (fun v => squaredNorm v = r)

private theorem shell_large (D m : ℕ) :
    ∃ r, m ^ D ≤ (D * m ^ 2 + 1) * (shell D m r).card := by
  classical
  let bound := D * m ^ 2 + 1
  let radius (v : Fin D → Fin m) : Fin bound :=
    ⟨squaredNorm v, Nat.lt_succ_of_le (squaredNorm_le v)⟩
  obtain ⟨r, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin bound))
    (fun r => (shell D m r.val).card) ⟨⟨0, by simp [bound]⟩, Finset.mem_univ _⟩
  refine ⟨r.val, ?_⟩
  have hsum : (∑ a : Fin bound, (shell D m a.val).card) = m ^ D := by
    have h := Finset.sum_fiberwise (Finset.univ : Finset (Fin D → Fin m)) radius (fun _ => (1 : ℕ))
    simpa [shell, radius, Fin.ext_iff] using h
  rw [← hsum]
  calc
    _ ≤ ∑ _a : Fin bound, (shell D m r.val).card :=
      Finset.sum_le_sum (fun a ha => hmax a ha)
    _ = _ := by simp [bound]

private theorem equal_of_mean_on_shell {D L m R : ℕ} (v : Fin L → Fin D → Fin m)
    (c : Fin D → Fin m) (hv : ∀ i, squaredNorm (v i) = R) (hc : squaredNorm c = R)
    (hmean : ∀ j, (∑ i, (v i j).val) = L * (c j).val) : ∀ i, v i = c := by
  classical
  let x (i : Fin L) (j : Fin D) : ℤ := (v i j).val
  let z (j : Fin D) : ℤ := (c j).val
  have hq (i : Fin L) : (∑ j, (x i j)^2) = (R : ℤ) := by
    dsimp [x]
    exact_mod_cast hv i
  have hz : (∑ j, (z j)^2) = (R : ℤ) := by
    dsimp [z]
    exact_mod_cast hc
  have hm (j : Fin D) : (∑ i, x i j) = (L : ℤ) * z j := by
    dsimp [x, z]
    exact_mod_cast hmean j
  have hcross : (∑ i, ∑ j, x i j * z j) = (L : ℤ) * (R : ℤ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hm, mul_assoc, ← pow_two, ← Finset.mul_sum, hz]
  have hrow (i : Fin L) : (∑ j, (x i j - z j) ^ 2) =
      (R : ℤ) + R - 2 * ∑ j, x i j * z j := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq, hz]
    have he : (∑ j, 2 * x i j * z j) = 2 * ∑ j, x i j * z j := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [he]
    ring
  have htotal : (∑ i, ∑ j, (x i j - z j) ^ 2) = 0 := by
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross]
    simp
    ring
  intro i
  funext j
  apply Fin.ext
  have hzero (i : Fin L) : (∑ j, (x i j - z j) ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp
      htotal i (Finset.mem_univ i)
  have hsq : (x i j - z j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (hzero i) j (Finset.mem_univ j)
  have hdiff : x i j - z j = 0 := by
    rw [pow_two, mul_eq_zero] at hsq
    exact hsq.elim id id
  have he := sub_eq_zero.mp hdiff
  dsimp [x, z] at he
  exact_mod_cast he

/-- The length-L average-free property for finite sets of natural numbers. -/
def AverageFree (L : ℕ) (B : Finset ℕ) : Prop :=
  ∀ (x : Fin L → ℕ) (y : ℕ), (∀ i, x i ∈ B) → y ∈ B →
    (∑ i, x i) = L * y → ∀ i, x i = y

/-- The sphere construction before choosing any growth scale for the parameters. -/
theorem exists_averageFree_sphere {L D m : ℕ} (hL : 2 ≤ L) (hm : 2 ≤ m) :
    ∃ B : Finset ℕ, AverageFree L B ∧
      (∀ a ∈ B, a < (L * m) ^ D) ∧ m ^ D ≤ (D * m ^ 2 + 1) * B.card := by
  classical
  let b := L * m
  have hb : 1 < b := by dsimp [b]; nlinarith
  let encode (v : Fin D → Fin m) := digitCode b (fun j => (v j).val)
  have hd (v : Fin D → Fin m) (j : Fin D) : (v j).val < b := by
    have hj := (v j).isLt
    dsimp [b]
    nlinarith
  have hinj : Function.Injective encode := by
    intro v w h
    have he := digitCode_inj hb (hd v) (hd w) h
    funext j
    exact Fin.ext (congrFun he j)
  obtain ⟨R, hsize⟩ := shell_large D m
  let B := (shell D m R).image encode
  refine ⟨B, ?_, fun a ha => ?_, ?_⟩
  · intro x y hx hy hmean
    choose v hvR hv using fun i => Finset.mem_image.mp (hx i)
    obtain ⟨c, hcR, hc⟩ := Finset.mem_image.mp hy
    have hcode : digitCode b (fun j => ∑ i, (v i j).val) =
        digitCode b (fun j => L * (c j).val) := by
      calc
        _ = ∑ i, ∑ j, (v i j).val * b ^ j.val := by
          rw [digitCode_eq_sum]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
        _ = ∑ i, x i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← digitCode_eq_sum]
          exact hv i
        _ = L * y := hmean
        _ = _ := by
          rw [← hc]
          change L * digitCode b (fun j => (c j).val) = _
          rw [digitCode_eq_sum, digitCode_eq_sum, Finset.mul_sum]
          simp_rw [mul_assoc]
    have hvb (j : Fin D) : (∑ i, (v i j).val) < b := by
      have hsum : (∑ i, (v i j).val) ≤ L * (m - 1) := by
        have hh (i : Fin L) : (v i j).val ≤ m - 1 := by have := (v i j).isLt; omega
        simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)
      exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega : m - 1 < m) (by omega))
    have hcb (j : Fin D) : L * (c j).val < b :=
      Nat.mul_lt_mul_of_pos_left (c j).isLt (by omega)
    have hvec := digitCode_inj hb hvb hcb hcode
    have hsame := equal_of_mean_on_shell v c
      (fun i => (Finset.mem_filter.mp (hvR i)).2) (Finset.mem_filter.mp hcR).2
      (fun j => congrFun hvec j)
    intro i
    rw [← hv i, ← hc, hsame i]
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact digitCode_lt hb (hd v)
  · rw [Finset.card_image_of_injective _ hinj]
    exact hsize

end NLA.TR28

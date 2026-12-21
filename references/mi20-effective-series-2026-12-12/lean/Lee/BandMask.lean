import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Two overlapping sine windows per integer spectral level.
The correlation estimates include the crossing of a window boundary.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Real

theorem bandMask_sq_le (h : ℕ) : (h:ℝ)^2 ≤ 2^(2*h) := by
  rw [Nat.mul_comm, pow_mul]
  have h₀ : (h:ℝ) ≤ 2^h := by exact_mod_cast (Nat.lt_two_pow_self (n := h)).le
  exact pow_le_pow_left₀ (by positivity) h₀ 2

namespace Window
variable {M : ℤ}

def angle (M j : ℤ) := π / 2 * (↑(j % M) : ℝ) / M

def mask (M i j : ℤ) : ℝ :=
  (if i = j / M then cos (angle M j) else 0) +
  (if i = j / M + 1 then sin (angle M j) else 0)

lemma angle_mem (hm : 0 < M) (j : ℤ) : 0 ≤ angle M j ∧ angle M j ≤ π / 2 := by
  have hr : (0:ℝ) ≤ ↑(j % M) := by exact_mod_cast Int.emod_nonneg j hm.ne'
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hs : (↑(j % M) : ℝ) ≤ M := by exact_mod_cast (Int.emod_lt_of_pos j hm).le
  unfold angle
  exact ⟨by positivity, (div_le_iff₀ hm').mpr (mul_le_mul_of_nonneg_left hs (by positivity))⟩

lemma sine_nonneg (hm : 0 < M) (j : ℤ) : 0 ≤ sin (angle M j) := by
  obtain ⟨hl,hu⟩ := angle_mem hm j
  exact sin_nonneg_of_nonneg_of_le_pi hl (by linarith)

lemma cosine_nonneg (hm : 0 < M) (j : ℤ) : 0 ≤ cos (angle M j) := by
  obtain ⟨hl,hu⟩ := angle_mem hm j
  exact cos_nonneg_of_mem_Icc ⟨by linarith, hu⟩

lemma mask_nonneg (hm : 0 < M) (i j : ℤ) : 0 ≤ mask M i j := by
  have hc := cosine_nonneg hm j
  have hs := sine_nonneg hm j
  unfold mask
  split_ifs <;> linarith

lemma mask_support {i j : ℤ} (hne : mask M i j ≠ 0) : i = j / M ∨ i = j / M + 1 := by
  by_contra! h
  exact hne (by simp [mask, h.1, h.2])

lemma mask_left (M j : ℤ) : mask M (j / M) j = cos (angle M j) := by
  simp [mask]

lemma mask_right (M j : ℤ) : mask M (j / M + 1) j = sin (angle M j) := by
  simp [mask]

lemma mask_width (hm : 0 < M) {i j h : ℤ} (hb : 2*M ≤ h) (hne : mask M i j ≠ 0) :
    M*(i-1) ≤ j ∧ j < M*(i-1) + h := by
  have hr := Int.emod_nonneg j hm.ne'
  have hs := Int.emod_lt_of_pos j hm
  have he := Int.emod_add_mul_ediv j M
  rcases mask_support hne with rfl | rfl <;> constructor <;> linarith

lemma mask_lower (hm : 0 < M) {i j : ℤ} (hne : mask M i j ≠ 0) :
    1 ≤ (M:ℝ) * mask M i j := by
  obtain ⟨hl,hu⟩ := angle_mem hm j
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hπ := Real.pi_pos
  rcases mask_support hne with rfl | rfl
  · rw [mask_left]
    have hb := Real.mul_le_sin (x := π / 2 - angle M j) (by linarith) (by linarith)
    rw [sin_pi_div_two_sub] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hm'.le)
    have h₀ : (1:ℝ) ≤ M - (↑(j % M) : ℝ) := by
      exact_mod_cast (show 1 ≤ M - j % M by have := Int.emod_lt_of_pos j hm; omega)
    convert h₀ using 1
    unfold angle
    field_simp
  · rw [mask_right] at hne ⊢
    have hr : j % M ≠ 0 := by
      intro he
      simp [angle, he] at hne
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_le_sin hl hu) hm'.le)
    have h₀ : (1:ℝ) ≤ ↑(j % M) := by
      exact_mod_cast (show 1 ≤ j % M by have := Int.emod_nonneg j hm.ne'; omega)
    convert h₀ using 1
    unfold angle
    field_simp

lemma dot_formula {S : Finset ℤ} {j : ℤ} (hj : j / M ∈ S) (hj' : j / M + 1 ∈ S)
    (k : ℤ) :
    ∑ i ∈ S, mask M i j * mask M i k =
      cos (angle M j) * mask M (j / M) k + sin (angle M j) * mask M (j / M + 1) k := by
  have h (i : ℤ) :
      mask M i j * mask M i k =
      (if i = j / M then cos (angle M j) * mask M i k else 0) +
      (if i = j / M + 1 then sin (angle M j) * mask M i k else 0) := by
    rw [mask, add_mul, ite_mul, ite_mul, zero_mul]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hj, ite_eq_left hj']

lemma mask_square {S : Finset ℤ} {j : ℤ} (hj : j / M ∈ S) (hj' : j / M + 1 ∈ S) :
    ∑ i ∈ S, mask M i j ^ 2 = 1 := by
  simp only [sq, dot_formula hj hj', mask_left, mask_right]
  simpa only [sq] using Real.cos_sq_add_sin_sq (angle M j)

lemma dot_upper {S : Finset ℤ} {j k : ℤ}
    (hj : j / M ∈ S) (hj' : j / M + 1 ∈ S) (hk : k / M ∈ S) (hk' : k / M + 1 ∈ S) :
    ∑ i ∈ S, mask M i j * mask M i k ≤ 1 := by
  have ha : ∑ i ∈ S, (2 * (mask M i j * mask M i k)) ≤
      ∑ i ∈ S, (mask M i j ^ 2 + mask M i k ^ 2) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    nlinarith [sq_nonneg (mask M i j - mask M i k)]
  rw [←Finset.mul_sum, Finset.sum_add_distrib, mask_square hj hj', mask_square hk hk'] at ha
  linarith

lemma step_sq (hm : 0 < M) {h : ℝ} (hh : 0 < h) (hh' : 5*h ≤ 11*M) (x : ℝ) :
    (π / 2 * x / M)^2 / 2 ≤ 10*x^2/h^2 := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have h₀ : (π * h)^2 ≤ 80 * (M:ℝ)^2 := by
    have h₁ : π * h ≤ 44 / 5 * M := by nlinarith [pi_lt_four]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    nlinarith [sq_nonneg (M:ℝ)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg x)]

lemma dot_lower_small {S : Finset ℤ} {j k : ℤ} (hm : 0 < M)
    (hj : j / M ∈ S) (hj' : j / M + 1 ∈ S) (hjk : j ≤ k) (hle : k / M ≤ j / M + 1) :
    cos (π / 2 * ((k:ℝ)-j) / M) ≤ ∑ i ∈ S, mask M i j * mask M i k := by
  rw [dot_formula hj hj']
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have eqj : (↑(j % M) : ℝ) + M * ↑(j/M) = j := by exact_mod_cast Int.emod_add_mul_ediv j M
  have eqk : (↑(k % M) : ℝ) + M * ↑(k/M) = k := by exact_mod_cast Int.emod_add_mul_ediv k M
  have hmin := Int.ediv_le_ediv hm hjk
  rcases hmin.eq_or_lt with he | hl
  · rw [he] at eqj
    have ha : π / 2 * ((k:ℝ)-j) / M = angle M k - angle M j := by
      have hb : (k:ℝ)-j = (↑(k % M) : ℝ) - ↑(j % M) := by linarith
      rw [hb]
      unfold angle
      ring
    rw [ha, Real.cos_sub, he, mask_left, mask_right, mul_comm (cos _), mul_comm (sin _)]
  · have he : k / M = j / M + 1 := by omega
    rw [he] at eqk
    push_cast at eqk
    have ha : π / 2 * ((k:ℝ)-j) / M = π / 2 - (angle M j - angle M k) := by
      have hb : (k:ℝ)-j = (↑(k % M) : ℝ) - ↑(j % M) + M := by linarith
      rw [hb]
      unfold angle
      field_simp
      ring
    rw [ha, Real.cos_pi_div_two_sub, Real.sin_sub, ←he, mask_left]
    have hb := mul_nonneg (cosine_nonneg hm j) (mask_nonneg hm (j / M) k)
    have hc := mul_nonneg (cosine_nonneg hm j) (sine_nonneg hm k)
    linarith

lemma dot_lower {S : Finset ℤ} {j k : ℤ} (hm : 0 < M)
    {h : ℝ} (hh : 0 < h) (hh' : 5*h ≤ 11*M)
    (hj : j / M ∈ S) (hj' : j / M + 1 ∈ S) (hjk : j ≤ k) :
    1 - ∑ i ∈ S, mask M i j * mask M i k ≤ 10*((k:ℝ)-j)^2 / h^2 := by
  by_cases hle : k / M ≤ j / M + 1
  · have ha := dot_lower_small hm hj hj' hjk hle
    linarith [Real.one_sub_sq_div_two_le_cos (x := π / 2 * ((k:ℝ)-j) / M),
      step_sq hm hh hh' ((k:ℝ)-j)]
  · have hs : 0 ≤ ∑ i ∈ S, mask M i j * mask M i k :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mask_nonneg hm _ _) (mask_nonneg hm _ _)
    have hl : j / M + 2 ≤ k / M := by omega
    have hd : M ≤ k - j := by
      linarith [Int.emod_add_mul_ediv j M, Int.emod_add_mul_ediv k M,
        Int.emod_nonneg k hm.ne', Int.emod_lt_of_pos j hm, mul_le_mul_of_nonneg_left hl hm.le]
    have hd' : (M:ℝ) ≤ k - (j:ℝ) := by exact_mod_cast hd
    have hk : h ≤ 3 * ((k:ℝ)-j) := by linarith
    have hh₂ := pow_le_pow_left₀ hh.le hk 2
    refine le_trans (sub_le_self 1 hs) ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((k:ℝ)-j)]

lemma dot_abs {S : Finset ℤ} {j k : ℤ} (hm : 0 < M)
    {h : ℝ} (hh : 0 < h) (hh' : 5*h ≤ 11*M)
    (hj : j / M ∈ S) (hj' : j / M + 1 ∈ S) (hk : k / M ∈ S) (hk' : k / M + 1 ∈ S) :
    |1 - ∑ i ∈ S, mask M i j * mask M i k| ≤ 10*((j:ℝ)-k)^2 / h^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (dot_upper hj hj' hk hk'))]
  rcases le_total j k with h₁ | h₂
  · rw [sub_sq_comm]
    exact dot_lower hm hh hh' hj hj' h₁
  · simp_rw [mul_comm (mask M _ j) (mask M _ k)]
    exact dot_lower hm hh hh' hk hk' h₂

end Window

open Window

/-- Only the two neighbouring windows are active at each integer label.
Truncating the family to the windows met by a finite list preserves both
the partition identity and the error on each pair of labels. -/
theorem bandMask_strong {ι : Type} [Fintype ι] (h : ℕ) (hh : (1000:ℝ) ≤ h) (j : ι → ℤ) :
    ∃ (l : ℕ) (φ : Fin l → ι → ℝ) (a : Fin l → ℤ),
      (∀ b, ∑ i, φ i b ^ 2 = 1) ∧ (∀ i b, 0 ≤ φ i b) ∧
      (∀ i b, φ i b ≠ 0 → a i ≤ j b ∧ j b < a i + h) ∧
      (∀ b c, |1 - ∑ i, φ i b * φ i c| ≤ 10*((j b:ℝ) - (j c:ℝ))^2 / (h:ℝ)^2) ∧
      (∀ i b, φ i b ≠ 0 → 1 ≤ (h:ℝ)^2 * φ i b ^ 2) := by
  classical
  let M := (h:ℤ) / 2
  have hh' : 1000 ≤ h := by exact_mod_cast hh
  have hm : 0 < M := by unfold M; omega
  have hm' : (M:ℝ) ≤ h := by
    exact_mod_cast (show M ≤ (h:ℤ) by unfold M; omega)
  have hw : 2*M ≤ h := by unfold M; omega
  have hr : 5 * (h:ℝ) ≤ 11 * M := by
    exact_mod_cast (show 5 * (h:ℤ) ≤ 11 * M by unfold M; omega)
  let S := (Finset.univ.image fun b => j b / M) ∪
    (Finset.univ.image fun b => j b / M + 1)
  have hj (b : ι) : j b / M ∈ S :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hj' (b : ι) : j b / M + 1 ∈ S :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  let e := (Fintype.equivFin ↥S).symm
  have he (f : ℤ → ℝ) : ∑ i, f (e i) = ∑ i ∈ S, f i := by
    rw [← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  refine ⟨_, fun i b => mask M (e i) (j b), fun i => M * ((e i : ℤ)-1), ?_,
    fun i b => mask_nonneg hm _ _, fun i b hne => mask_width hm hw hne, ?_, ?_⟩
  · intro b
    rw [he (fun i => mask M i (j b) ^ 2)]
    exact mask_square (hj b) (hj' b)
  · intro b c
    rw [he (fun i => mask M i (j b) * mask M i (j c))]
    exact dot_abs hm (by linarith) hr (hj b) (hj' b) (hj c) (hj' c)
  · intro i b hne
    have hc := (mask_lower hm hne).trans
      (mul_le_mul_of_nonneg_right hm' (mask_nonneg hm _ _))
    simpa only [one_pow, mul_pow] using pow_le_pow_left₀ (by norm_num) hc 2

theorem bandMask {ι : Type} [Fintype ι] (h : ℕ) (hh : (1000:ℝ) ≤ h) (j : ι → ℤ) :
    ∃ (l : ℕ) (φ : Fin l → ι → ℝ) (a : Fin l → ℤ),
      (∀ b, ∑ i, φ i b ^ 2 = 1) ∧ (∀ i b, 0 ≤ φ i b) ∧
      (∀ i b, φ i b ≠ 0 → a i ≤ j b ∧ j b < a i + h) ∧
      (∀ b c, |1 - ∑ i, φ i b * φ i c| ≤ 10*((j b:ℝ) - (j c:ℝ))^2 / (h:ℝ)^2) := by
  obtain ⟨l, φ, a, hn, hp, hw, hd, _⟩ := bandMask_strong h hh j
  exact ⟨l, φ, a, hn, hp, hw, hd⟩

end Lee.Cert

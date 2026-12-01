import Mathlib

open Polynomial Matrix Set

namespace IE28

/-- The collocation matrix `A_ij = ∫₀^{c_i} ℓ_j(t) dt`. -/
noncomputable def collocation {s : ℕ} (c : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => ∫ t in (0 : ℝ)..(c i), (Lagrange.basis Finset.univ c j).eval t

/-- `A` integrates polynomials of degree less than `s` exactly. -/
lemma collocation_mulVec {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c) (p : ℝ[X])
    (_hs : 0 < s) (hdeg : p.natDegree ≤ s) (h0 : p.eval 0 = 0) :
    collocation c *ᵥ (fun i => (derivative p).eval (c i)) = fun i => p.eval (c i) := by
  have hd : (derivative p).degree < (Finset.univ : Finset (Fin s)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    by_cases hp : p.natDegree = 0
    · rw [natDegree_eq_zero] at hp
      obtain ⟨x, rfl⟩ := hp
      rw [derivative_C, degree_zero]; exact WithBot.bot_lt_coe _
    · have h1 : (derivative p).natDegree < p.natDegree := natDegree_derivative_lt hp
      calc (derivative p).degree ≤ ((derivative p).natDegree : WithBot ℕ) := degree_le_natDegree
        _ < (s : WithBot ℕ) := by exact_mod_cast lt_of_lt_of_le h1 hdeg
  have hL := Lagrange.eq_interpolate (s := Finset.univ) (v := c) (hc.injOn) hd
  rw [Lagrange.interpolate_apply] at hL
  ext i
  have hint : ∫ t in (0 : ℝ)..(c i), (derivative p).eval t = p.eval (c i) - p.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
      ((derivative p).continuous.intervalIntegrable _ _)
  rw [h0, sub_zero] at hint
  rw [← hint]
  have hL' : ∀ t, (derivative p).eval t =
      ∑ j, (derivative p).eval (c j) * (Lagrange.basis Finset.univ c j).eval t := fun t => by
    conv_lhs => rw [hL]
    rw [eval_finsetSum]
    simp only [eval_mul, eval_C]
  simp_rw [Matrix.mulVec, dotProduct, collocation, Matrix.of_apply]
  rw [intervalIntegral.integral_congr (g := fun t => ∑ j, (derivative p).eval (c j) *
    (Lagrange.basis Finset.univ c j).eval t) (fun t _ => hL' t)]
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => ((Polynomial.continuous _).const_mul _ |>.intervalIntegrable _ _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, mul_comm]

/-- **Chain criterion.**  A chain of polynomials `e 0, e 1, …, e s` with
`d e_j' = e_j + ρ e_{j+1}` on the nodes forces `I - D⁻¹ A` to be nilpotent. -/
theorem chain_criterion {s : ℕ} (hs : 0 < s) {c d : Fin s → ℝ} (hc : Function.Injective c)
    (hc0 : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0) (e : ℕ → ℝ[X]) (ρ : ℝ) (hρ : ρ ≠ 0)
    (hdeg : ∀ j, j < s → (e j).natDegree ≤ s) (h0 : ∀ j, j < s → (e j).eval 0 = 0)
    (hstep : ∀ j, j < s → ∀ i, d i * (derivative (e j)).eval (c i) =
      (e j).eval (c i) + ρ * (e (j + 1)).eval (c i))
    (hend : ∀ i, (e s).eval (c i) = 0) (hne : e (s - 1) ≠ 0) :
    (1 - (Matrix.diagonal d)⁻¹ * collocation c) ^ s = 0 := by
  classical
  set A := collocation c with hA
  set v : ℕ → Fin s → ℝ := fun j i => (e j).eval (c i) with hv
  have hDinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd]
  set U := A * (Matrix.diagonal d)⁻¹ with hU
  set N := (1 : Matrix (Fin s) (Fin s) ℝ) - U with hN
  have hUv : ∀ j, j < s → U *ᵥ (v j + ρ • v (j + 1)) = v j := fun j hj => by
    rw [hU, ← Matrix.mulVec_mulVec]
    have : (Matrix.diagonal d)⁻¹ *ᵥ (v j + ρ • v (j + 1)) =
        fun i => (derivative (e j)).eval (c i) := by
      ext i
      rw [hDinv, Matrix.mulVec_diagonal]
      simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hstep j hj i, ← mul_assoc, inv_mul_cancel₀ (hd i), one_mul]
    rw [this, hA, collocation_mulVec hc (e j) hs (hdeg j hj) (h0 j hj)]
  have hvs : v s = 0 := by ext i; exact hend i
  have hNv : ∀ j, j < s → N *ᵥ v j = ρ • (U *ᵥ v (j + 1)) := fun j hj => by
    have := hUv j hj
    rw [Matrix.mulVec_add, Matrix.mulVec_smul] at this
    rw [hN, Matrix.sub_mulVec, Matrix.one_mulVec]
    nth_rewrite 1 [← this]
    rw [add_sub_cancel_left]
  have hcomm : Commute N U := by
    rw [hN]; exact (Commute.one_left U).sub_left (Commute.refl U)
  have hpow : ∀ k j, j + k ≤ s → (N ^ k) *ᵥ v j = ρ ^ k • ((U ^ k) *ᵥ v (j + k)) := by
    intro k
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hjk
      have h1 : N ^ (k + 1) = N ^ k * N := pow_succ N k
      rw [h1, ← Matrix.mulVec_mulVec, hNv j (by omega), Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        (hcomm.pow_left k).eq, ← Matrix.mulVec_mulVec, ih (j + 1) (by omega), Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, ← pow_succ', smul_smul, ← pow_succ',
        show j + 1 + k = j + (k + 1) by ring]
  have hkill : ∀ j, j ≤ s → (N ^ s) *ᵥ v j = 0 := fun j hj => by
    have h1 : N ^ s = N ^ j * N ^ (s - j) := by rw [← pow_add]; congr 1; omega
    rw [h1, ← Matrix.mulVec_mulVec, hpow (s - j) j (by omega), show j + (s - j) = s by omega, hvs,
      Matrix.mulVec_zero, smul_zero, Matrix.mulVec_zero]
  have hlast : v (s - 1) ≠ 0 := by
    intro hz
    apply hne
    by_contra hcon
    have hroots : (insert 0 (Finset.univ.image c)).val ⊆ (e (s - 1)).roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_insert] at hx
      rw [mem_roots hcon, IsRoot.def]
      rcases hx with rfl | hx
      · exact h0 _ (by omega)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact congrFun hz i
    have hcard : (insert 0 (Finset.univ.image c)).card = s + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hc, Finset.card_univ,
        Fintype.card_fin]
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hc0 i hi
    have h1 := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hroots)
    have h2 := (e (s - 1)).card_roots'
    have h3 := hdeg (s - 1) (by omega)
    have h4 : (insert 0 (Finset.univ.image c)).val.card = s + 1 := hcard
    omega
  have hUlast : ∀ k, (U ^ k) *ᵥ v (s - 1) = v (s - 1) := by
    have h1 : U *ᵥ v (s - 1) = v (s - 1) := by
      have := hUv (s - 1) (by omega)
      rwa [show s - 1 + 1 = s by omega, hvs, smul_zero, add_zero] at this
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]
  have hLI : LinearIndependent ℝ (fun j : Fin s => v j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ n, ∀ j : Fin s, j.val = n → g j = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro j hj
        have h1 := congrArg (fun w => (N ^ (s - 1 - n)) *ᵥ w) hg
        simp only [Matrix.mulVec_zero] at h1
        rw [Matrix.mulVec_sum] at h1
        rw [Finset.sum_eq_single j] at h1
        · rw [Matrix.mulVec_smul, hpow (s - 1 - n) j (by omega),
            show (j : ℕ) + (s - 1 - n) = s - 1 by omega, hUlast, smul_smul] at h1
          rcases smul_eq_zero.mp h1 with h2 | h2
          · exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hρ)
          · exact absurd h2 hlast
        · intro i _ hij
          rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with hlt | hgt
          · rw [ih i (by omega) i rfl, zero_smul, Matrix.mulVec_zero]
          · rw [Matrix.mulVec_smul]
            have h2 : N ^ (s - 1 - n) = N ^ (s - 1 - n - (s - i)) * N ^ (s - i) := by
              rw [← pow_add]; congr 1; omega
            rw [h2, ← Matrix.mulVec_mulVec, hpow (s - i) i (by omega),
              show (i : ℕ) + (s - i) = s by omega, hvs, Matrix.mulVec_zero, smul_zero,
              Matrix.mulVec_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
    exact fun j => key j j rfl
  have hspan : Submodule.span ℝ (Set.range fun j : Fin s => v j) = ⊤ :=
    hLI.span_eq_top_of_card_eq_finrank' (by simp)
  have hNs : N ^ s = 0 := by
    have : Matrix.toLin' (N ^ s) = 0 := by
      apply LinearMap.ext_on hspan
      rintro _ ⟨j, rfl⟩
      rw [Matrix.toLin'_apply, LinearMap.zero_apply]
      exact hkill j j.isLt.le
    exact (Matrix.toLin').map_eq_zero_iff.mp this
  have hdd : (Matrix.diagonal d)⁻¹ * Matrix.diagonal d = 1 := by
    rw [hDinv, Matrix.diagonal_mul_diagonal]; simp [hd]
  have hdd' : Matrix.diagonal d * (Matrix.diagonal d)⁻¹ = 1 := mul_eq_one_comm.mp hdd
  have hsim : 1 - (Matrix.diagonal d)⁻¹ * A = (Matrix.diagonal d)⁻¹ * N * Matrix.diagonal d := by
    rw [hN, hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hdd]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hdd, Matrix.mul_one]
  have hsimpow : ∀ k, ((Matrix.diagonal d)⁻¹ * N * Matrix.diagonal d) ^ k =
      (Matrix.diagonal d)⁻¹ * N ^ k * Matrix.diagonal d := by
    intro k
    induction k with
    | zero => simp [hdd]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc (Matrix.diagonal d)⁻¹ * N ^ k * Matrix.diagonal d *
            ((Matrix.diagonal d)⁻¹ * N * Matrix.diagonal d)
          = (Matrix.diagonal d)⁻¹ * N ^ k * (Matrix.diagonal d * (Matrix.diagonal d)⁻¹) * N *
            Matrix.diagonal d := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hdd', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hsim, hsimpow, hNs, Matrix.mul_zero, Matrix.zero_mul]

/-- The catalog's equivalent determinant form: `det ((1-t) D + t A) = det D` for every real `t`. -/
theorem det_identity {s : ℕ} {d : Fin s → ℝ} (hd : ∀ i, d i ≠ 0) (A : Matrix (Fin s) (Fin s) ℝ)
    (h : (1 - (Matrix.diagonal d)⁻¹ * A) ^ s = 0) (t : ℝ) :
    ((1 - t) • Matrix.diagonal d + t • A).det = (Matrix.diagonal d).det := by
  set N := 1 - (Matrix.diagonal d)⁻¹ * A with hN
  have hu : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hDN : Matrix.diagonal d * N = Matrix.diagonal d - A := by
    rw [hN, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  by_cases ht : t = 0
  · subst ht; simp
  have hchar : N.charpoly = X ^ s := by
    have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨s, h⟩
    rw [Fintype.card_fin] at h1
    exact sub_eq_zero.mp h1.eq_zero
  have hdet : (Matrix.scalar (Fin s) t⁻¹ - N).det = t⁻¹ ^ s := by
    rw [← Matrix.eval_charpoly, hchar, eval_pow, eval_X]
  have hfac : (1 - t) • Matrix.diagonal d + t • A =
      Matrix.diagonal d * (t • (Matrix.scalar (Fin s) t⁻¹ - N)) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, hDN, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
    have : Matrix.diagonal (fun i => d i * t⁻¹) = t⁻¹ • Matrix.diagonal d := by
      rw [← Matrix.diagonal_smul]; congr 1; ext i; simp [mul_comm]
    rw [this, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul, sub_smul, one_smul, smul_sub]
    abel
  rw [hfac, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, hdet, ← mul_pow,
    mul_inv_cancel₀ ht, one_pow, mul_one]

/-- Rolle's theorem along a finite strictly increasing list of zeros. -/
lemma rolle_list {k : ℕ} {φ φ' : ℝ → ℝ} {x : Fin (k + 2) → ℝ} (hx : StrictMono x)
    (hcont : ContinuousOn φ (Icc (x 0) (x (Fin.last _)))) (hz : ∀ i, φ (x i) = 0)
    (hd : ∀ t ∈ Ioo (x 0) (x (Fin.last _)), HasDerivAt φ (φ' t) t) :
    ∃ y : Fin (k + 1) → ℝ, StrictMono y ∧
      ∀ i, y i ∈ Ioo (x 0) (x (Fin.last _)) ∧ φ' (y i) = 0 := by
  have step : ∀ i : Fin (k + 1), ∃ y ∈ Ioo (x i.castSucc) (x i.succ), φ' y = 0 := fun i => by
    have h1 : x 0 ≤ x i.castSucc := hx.monotone (Fin.zero_le _)
    have h2 : x i.succ ≤ x (Fin.last _) := hx.monotone (Fin.le_last _)
    exact exists_hasDerivAt_eq_zero (hx i.castSucc_lt_succ) (hcont.mono (Icc_subset_Icc h1 h2))
      (by rw [hz, hz]) fun t ht => hd t ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  choose y hy hy0 using step
  refine ⟨y, ?_, fun i => ⟨⟨?_, ?_⟩, hy0 i⟩⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    calc y i.castSucc < x (i.castSucc).succ := (hy _).2
      _ = x (i.succ).castSucc := by rw [Fin.succ_castSucc]
      _ < y i.succ := (hy _).1
  · exact lt_of_le_of_lt (hx.monotone (Fin.zero_le _)) (hy i).1
  · exact lt_of_lt_of_le (hy i).2 (hx.monotone (Fin.le_last _))

/-- One step of the root-counting recursion. -/
lemma roots_step {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (f g : ℝ[X])
    (hg : g = (C A * (1 - X) - C B * X) * f + X * (1 - X) * derivative f) {k : ℕ}
    (h : ∃ y : Fin k → ℝ, StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1 ∧ f.eval (y i) = 0) :
    ∃ y : Fin (k + 1) → ℝ, StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1 ∧ g.eval (y i) = 0 := by
  obtain ⟨y, hy, hy0⟩ := h
  set x : Fin (k + 2) → ℝ := Fin.cons 0 (Fin.snoc y 1) with hxdef
  have hx0 : x 0 = 0 := by rw [hxdef, Fin.cons_zero]
  have hxlast : x (Fin.last _) = 1 := by
    rw [hxdef, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  have hxmid : ∀ i : Fin k, x i.castSucc.succ = y i := fun i => by
    rw [hxdef, Fin.cons_succ, Fin.snoc_castSucc]
  have hxcases : ∀ i, x i = 0 ∨ x i = 1 ∨ ∃ j, x i = y j := fun i => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact Or.inl hx0
    · refine Fin.lastCases ?_ (fun j => ?_) i'
      · right; left; rw [Fin.succ_last]; exact hxlast
      · right; right; exact ⟨j, hxmid j⟩
  have hxmono : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, hxlast]
      rcases k with _ | k
      · have : (Fin.last 0).castSucc = (0 : Fin 2) := rfl
        rw [this, hx0]; exact zero_lt_one
      · have : (Fin.last (k + 1)).castSucc = (Fin.last k).castSucc.succ := by
          ext; simp
        rw [this, hxmid]; exact (hy0 _).1.2
    · rw [hxmid]
      rcases k with _ | k
      · exact j.elim0
      · refine Fin.cases ?_ (fun j' => ?_) j
        · have : (Fin.castSucc (Fin.castSucc (0 : Fin (k + 1)))) = 0 := rfl
          rw [this, hx0]; exact (hy0 _).1.1
        · have : (j'.succ.castSucc).castSucc = (j'.castSucc).castSucc.succ := by
            ext; simp
          rw [this, hxmid]
          exact hy Fin.castSucc_lt_succ
  set φ : ℝ → ℝ := fun t => t ^ A * (1 - t) ^ B * f.eval t with hφ
  set φ' : ℝ → ℝ := fun t => t ^ (A - 1) * (1 - t) ^ (B - 1) * g.eval t with hφ'
  have hcont : Continuous φ :=
    ((Real.continuous_rpow_const hA.le).mul
      ((Real.continuous_rpow_const hB.le).comp (continuous_const.sub continuous_id))).mul
      f.continuous
  have hz : ∀ i, φ (x i) = 0 := fun i => by
    rcases hxcases i with h | h | ⟨j, h⟩
    · rw [h, hφ]; simp [Real.zero_rpow hA.ne']
    · rw [h, hφ]; simp [Real.zero_rpow hB.ne']
    · rw [h, hφ]; simp [(hy0 j).2]
  have hder : ∀ t ∈ Ioo (x 0) (x (Fin.last _)), HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [hx0, hxlast] at ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have d1 := Real.hasDerivAt_rpow_const (x := t) (p := A) (Or.inl ht.1.ne')
    have d2 := (Real.hasDerivAt_rpow_const (x := 1 - t) (p := B) (Or.inl ht1.ne')).comp t
      ((hasDerivAt_id t).const_sub 1)
    have d3 := (d1.mul d2).mul (f.hasDerivAt t)
    refine d3.congr_deriv ?_
    have e1 : t ^ A = t ^ (A - 1) * t := by
      rw [← Real.rpow_add_one ht.1.ne']; congr 1; ring
    have e2 : (1 - t) ^ B = (1 - t) ^ (B - 1) * (1 - t) := by
      rw [← Real.rpow_add_one ht1.ne']; congr 1; ring
    simp only [hφ', hg, Function.comp_def, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one,
      Pi.mul_apply]
    rw [e1, e2]; ring
  obtain ⟨z, hz1, hz2⟩ := rolle_list hxmono hcont.continuousOn hz hder
  rw [hx0, hxlast] at hz2
  refine ⟨z, hz1, fun i => ⟨(hz2 i).1, ?_⟩⟩
  have h1 := (hz2 i).2
  simp only [hφ'] at h1
  have ht := (hz2 i).1
  have p1 : 0 < z i ^ (A - 1) := Real.rpow_pos_of_pos ht.1 _
  have p2 : 0 < (1 - z i) ^ (B - 1) := Real.rpow_pos_of_pos (by linarith [ht.2]) _
  exact (mul_eq_zero.mp h1).resolve_left (mul_pos p1 p2).ne'

/-! ### Family I: affine diagonals -/

/-- `E_0 = X^s`, `E_{j+1} = (1 - X) E_j' - a E_j`. -/
noncomputable def E (s : ℕ) (a : ℝ) : ℕ → ℝ[X]
  | 0 => X ^ s
  | j + 1 => (1 - X) * derivative (E s a j) - C a * E s a j

/-- the cofactors `E_j = X^{s-j} H_j` -/
noncomputable def H (s : ℕ) (a : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 => (C ((s : ℝ) - j) * (1 - X) - C a * X) * H s a j + X * (1 - X) * derivative (H s a j)

lemma E_eq (s : ℕ) (a : ℝ) : ∀ j, j ≤ s → E s a j = X ^ (s - j) * H s a j := by
  intro j
  induction j with
  | zero => intro _; simp [E, H]
  | succ j ih =>
    intro hj
    obtain ⟨k, hk⟩ : ∃ k, s - j = k + 1 := ⟨s - j - 1, by omega⟩
    have hk' : s - (j + 1) = k := by omega
    have hcast : ((s : ℝ) - j) = (k : ℝ) + 1 := by
      have : s = k + 1 + j := by omega
      rw [this]; push_cast; ring
    rw [E, H, ih (by omega), hk, hk', hcast, derivative_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, map_add, map_one, Nat.cast_add, Nat.cast_one, map_natCast]
    ring

/-- multiplication by `1 - X` composed with differentiation does not raise the degree -/
lemma natDegree_one_sub_X_mul_derivative (p : ℝ[X]) :
    ((1 - X) * derivative p).natDegree ≤ p.natDegree := by
  by_cases h : p.natDegree = 0
  · obtain ⟨x, hx⟩ := natDegree_eq_zero.mp h
    rw [← hx, derivative_C, mul_zero, natDegree_zero]; exact Nat.zero_le _
  · refine natDegree_mul_le.trans ?_
    have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
    have := natDegree_derivative_lt h
    omega

lemma E_natDegree (s : ℕ) (a : ℝ) : ∀ j, (E s a j).natDegree ≤ s := by
  intro j
  induction j with
  | zero => simp [E]
  | succ j ih =>
    rw [E]
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_one_sub_X_mul_derivative _).trans ih) ((natDegree_C_mul_le _ _).trans ih))

lemma E_eval_one (s : ℕ) (a : ℝ) : ∀ j, (E s a j).eval 1 = (-a) ^ j := by
  intro j
  induction j with
  | zero => simp [E]
  | succ j ih => rw [E]; simp [ih, pow_succ]; ring

/-- Closed form: `E_j(t) = (-1)^j ∑_k (-1)^k C(s,k) (k+a)^j (1-t)^k`. -/
lemma E_closed (s : ℕ) (a : ℝ) (j : ℕ) : E s a j = ∑ k ∈ Finset.range (s + 1),
    C ((-1) ^ j * (-1) ^ k * (s.choose k : ℝ) * ((k : ℝ) + a) ^ j) * (1 - X) ^ k := by
  induction j with
  | zero =>
    have h : (X : ℝ[X]) ^ s = (-(1 - X) + 1) ^ s := by congr 1; ring
    rw [E, h, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow]
    simp only [pow_zero, one_mul, mul_one, one_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  | succ j ih =>
    rw [E, ih, derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivative_C_mul]
    have hd : (1 - X) * derivative ((1 - X : ℝ[X]) ^ k) = -(C (k : ℝ)) * (1 - X) ^ k := by
      rcases k with _ | k
      · simp
      · rw [derivative_pow, derivative_sub, derivative_one, derivative_X, Nat.add_sub_cancel]
        ring
    rw [mul_left_comm, hd]
    simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, pow_succ]
    ring

lemma H_roots (s : ℕ) {a : ℝ} (ha : 0 < a) : ∀ j, j ≤ s →
    ∃ y : Fin j → ℝ, StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1 ∧ (H s a j).eval (y i) = 0 := by
  intro j
  induction j with
  | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih =>
    intro hj
    refine roots_step (A := (s : ℝ) - j) (B := a) ?_ ha (H s a j) (H s a (j + 1)) rfl
      (ih (by omega))
    have : (j : ℝ) < s := by exact_mod_cast hj
    linarith

/-- **IE-28, Family I.**  For every stage count `s ≥ 1` and every real `a > 0` there are nodes
`0 < c_1 < ⋯ < c_s < 1`, the roots of the explicit polynomial `E s a s`, for which the positive
affine diagonal `d_i = (1 - c_i)/a` makes `I - D⁻¹ A` nilpotent. -/
theorem affine_family {s : ℕ} (hs : 0 < s) {a : ℝ} (ha : 0 < a) :
    ∃ c : Fin s → ℝ, StrictMono c ∧ (∀ i, 0 < c i ∧ c i < 1) ∧
      (∀ i, ∑ k ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ k * (s.choose k : ℝ) * ((k : ℝ) + a) ^ s * (1 - c i) ^ k = 0) ∧
      (∀ i, 0 < (1 - c i) / a) ∧
      (1 - (Matrix.diagonal fun i => (1 - c i) / a)⁻¹ * collocation c) ^ s = 0 := by
  obtain ⟨c, hc, hc0⟩ := H_roots s ha s le_rfl
  have hroot : ∀ i, (E s a s).eval (c i) = 0 := fun i => by
    rw [E_eq s a s le_rfl, eval_mul, (hc0 i).2, mul_zero]
  have hpos : ∀ i, 0 < (1 - c i) / a := fun i => div_pos (by linarith [(hc0 i).1.2]) ha
  have hexp : ∀ i, ∑ k ∈ Finset.range (s + 1),
      (-1 : ℝ) ^ k * (s.choose k : ℝ) * ((k : ℝ) + a) ^ s * (1 - c i) ^ k = 0 := fun i => by
    have h := hroot i
    rw [E_closed, eval_finsetSum] at h
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X] at h
    have h2 : (-1 : ℝ) ^ s * ∑ k ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ k * (s.choose k : ℝ) * ((k : ℝ) + a) ^ s * (1 - c i) ^ k = 0 := by
      rw [Finset.mul_sum, ← h]
      exact Finset.sum_congr rfl fun k _ => by ring
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by norm_num))
  refine ⟨c, hc, fun i => (hc0 i).1, hexp, hpos, ?_⟩
  refine chain_criterion hs hc.injective (fun i => (hc0 i).1.1.ne') (fun i => (hpos i).ne')
    (E s a) (1 / a) (one_div_ne_zero ha.ne') (fun j _ => E_natDegree s a j) ?_ ?_ hroot ?_
  · intro j hj
    rw [E_eq s a j hj.le, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  · intro j _ i
    rw [E]; simp only [eval_sub, eval_mul, eval_one, eval_X, eval_C]
    field_simp; ring
  · intro h
    have h1 := E_eval_one s a (s - 1)
    rw [h, eval_zero] at h1
    exact pow_ne_zero _ (neg_ne_zero.mpr ha.ne') h1.symm

/-! ### Family II: quadratic diagonals -/

/-- `F_0 = X`, `F_{j+1} = X (1 - X) F_j' - γ F_j`. -/
noncomputable def F (γ : ℝ) : ℕ → ℝ[X]
  | 0 => X
  | j + 1 => X * (1 - X) * derivative (F γ j) - C γ * F γ j

/-- the cofactors `F_j = X G_j` -/
noncomputable def G (γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 => (C (1 - γ) * (1 - X) - C γ * X) * G γ j + X * (1 - X) * derivative (G γ j)

lemma F_eq (γ : ℝ) : ∀ j, F γ j = X * G γ j := by
  intro j
  induction j with
  | zero => simp [F, G]
  | succ j ih =>
    rw [F, G, ih, derivative_mul, derivative_X]
    simp only [map_sub, map_one]
    ring

lemma F_natDegree (γ : ℝ) : ∀ j, (F γ j).natDegree ≤ j + 1 := by
  intro j
  induction j with
  | zero => simp [F]
  | succ j ih =>
    rw [F, mul_assoc]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 := natDegree_one_sub_X_mul_derivative (F γ j)
      have h2 : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
      omega
    · exact (natDegree_C_mul_le _ _).trans (by omega)

lemma F_eval_one (γ : ℝ) : ∀ j, (F γ j).eval 1 = (-γ) ^ j := by
  intro j
  induction j with
  | zero => simp [F]
  | succ j ih => rw [F]; simp [ih, pow_succ]; ring

lemma G_roots {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (j : ℕ) :
    ∃ y : Fin j → ℝ, StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1 ∧ (G γ j).eval (y i) = 0 := by
  induction j with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih => exact roots_step (A := 1 - γ) (B := γ) (by linarith) h0 (G γ j) (G γ (j + 1)) rfl ih

/-- **IE-28, Family II.**  For every stage count `s ≥ 1` and every `γ ∈ (0,1)` there are nodes
`0 < c_1 < ⋯ < c_s < 1`, the roots of the explicit (Eulerian-type) polynomial `G γ s`, for which the
positive quadratic diagonal `d_i = c_i (1 - c_i)/γ` makes `I - D⁻¹ A` nilpotent. -/
theorem quadratic_family {s : ℕ} (hs : 0 < s) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ∃ c : Fin s → ℝ, StrictMono c ∧ (∀ i, 0 < c i ∧ c i < 1) ∧ (∀ i, (G γ s).eval (c i) = 0) ∧
      (∀ i, 0 < c i * (1 - c i) / γ) ∧
      (1 - (Matrix.diagonal fun i => c i * (1 - c i) / γ)⁻¹ * collocation c) ^ s = 0 := by
  obtain ⟨c, hc, hc0⟩ := G_roots h0 h1 s
  have hpos : ∀ i, 0 < c i * (1 - c i) / γ := fun i =>
    div_pos (mul_pos (hc0 i).1.1 (by linarith [(hc0 i).1.2])) h0
  refine ⟨c, hc, fun i => (hc0 i).1, fun i => (hc0 i).2, hpos, ?_⟩
  refine chain_criterion hs hc.injective (fun i => (hc0 i).1.1.ne') (fun i => (hpos i).ne')
    (F γ) (1 / γ) (one_div_ne_zero h0.ne') (fun j hj => (F_natDegree γ j).trans (by omega))
    ?_ ?_ ?_ ?_
  · intro j _
    rw [F_eq, eval_mul, eval_X, zero_mul]
  · intro j _ i
    rw [F]; simp only [eval_sub, eval_mul, eval_one, eval_X, eval_C]
    field_simp; ring
  · intro i
    rw [F_eq, eval_mul, (hc0 i).2, mul_zero]
  · intro h
    have h2 := F_eval_one γ (s - 1)
    rw [h, eval_zero] at h2
    exact pow_ne_zero _ (neg_ne_zero.mpr h0.ne') h2.symm

end IE28

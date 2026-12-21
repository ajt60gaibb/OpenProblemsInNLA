import Lee.PencilSize

/-!
The proposed matrix order after composing the block approximation and the
finite-depth construction. A purely numerical estimate bounds its logarithm.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Cost

def depth (m : ℕ) (e : ℝ) : ℕ := ⌈2 * Real.sqrt (Paper.K m / e)⌉₊

def cost (m : ℕ) (e : ℝ) : ℕ :=
  (depth m e + 1) * (block m e + 2) * ((m-1) * (block m e + 2)) ^ (depth m e)

variable {m : ℕ} {e : ℝ}

private theorem sqrt_bound (he' : e < 1) : Real.sqrt e ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using he'.le⟩

theorem depth_upper (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    (depth m e : ℝ) + 1 ≤ 12 * Real.sqrt m / Real.sqrt e := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have he'' := Real.sqrt_pos.mpr he
  have hs : Real.sqrt e ≤ Real.sqrt m :=
    (sqrt_bound he').trans (Real.one_le_sqrt.mpr hm')
  have hk := Paper.K_pos hm
  have h : (depth m e : ℝ) < 2 * Real.sqrt (Paper.K m / e) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hk.le, Paper.K, Real.sqrt_mul (by norm_num), h9] at h
  have ht := mul_lt_mul_of_pos_right h he''
  rw [add_mul, mul_assoc (2:ℝ), div_mul_cancel₀ _ he''.ne'] at ht
  apply (le_div_iff₀ he'').mpr
  linarith [Real.sqrt_nonneg (m:ℝ)]

theorem bandwidth_upper (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    (bandwidth m e : ℝ) ≤ 3601 * (m:ℝ) / Real.sqrt e := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have he'' := Real.sqrt_pos.mpr he
  have hk := Paper.K_pos hm
  have hs : Real.sqrt (Paper.K m * (1 + 2 * Paper.K m)) ≤ 18 * (m:ℝ) := by
    rw [Paper.K]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hn := nu_pos hm he
  have h : (bandwidth m e : ℝ) < 200 / Real.sqrt (nu m e) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [nu, Real.sqrt_div he.le, div_div_eq_mul_div] at h
  have ht := mul_lt_mul_of_pos_right h he''
  rw [add_mul, div_mul_cancel₀ _ he''.ne'] at ht
  apply (le_div_iff₀ he'').mpr
  linarith [sqrt_bound he']

private theorem log_product {d b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    Real.log (↑((d+1) * c * (b*c)^d) : ℝ) ≤
      ((d:ℝ)+1) * (1 + b + Real.log (c:ℝ)) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hd := Real.log_le_sub_one_of_pos (show 0 < (d:ℝ)+1 by positivity)
  have h := Real.log_le_sub_one_of_pos hb'
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hb'.ne' hc'.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)]

theorem cost_pos (hm : 2 ≤ m) (e : ℝ) : 0 < cost m e := by
  have hb : 0 < m-1 := by omega
  unfold cost
  positivity

theorem cost_log (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    Real.log (cost m e : ℝ) ≤ 5 * 10^11 * (m:ℝ) * Real.sqrt m / e := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hb : 0 < m - 1 := by omega
  have hbb : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  have hr := Real.sqrt_pos.mpr he
  have h1 : (m:ℝ) ≤ (m:ℝ) / Real.sqrt e := by
    apply (le_div_iff₀ hr).mpr
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sqrt_bound he')
  have h2 : 1 + ((m-1:ℕ):ℝ) + Real.log (↑(block m e + 2) : ℝ) ≤
      4 * 10^10 * (m:ℝ) / Real.sqrt e := by
    push_cast only [Nat.cast_add, Nat.cast_ofNat]
    have h3 := bandwidth_upper hm he he'
    rw [mul_div_assoc] at h3 ⊢
    linarith [block_log hm he he']
  have h0 := Real.log_natCast_nonneg (block m e + 2)
  calc
    _ ≤ _ := log_product (d := depth m e) (c := block m e + 2) hb (by omega)
    _ ≤ (12 * Real.sqrt m / Real.sqrt e) * (4 * 10^10 * (m:ℝ) / Real.sqrt e) :=
      mul_le_mul (depth_upper hm he he') h2 (by positivity) (by positivity)
    _ ≤ _ := by
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt he.le]
      apply div_le_div_of_nonneg_right _ he.le
      linarith [show 0 ≤ (m:ℝ) * Real.sqrt m by positivity]

end Lee.Cost

import Lee.TailCompare
import Lee.TailIntegral

/-!
The four one-variable spectral comparisons for a pencil imply a simultaneous
approximation of the three trace coordinates. The doubled block uses the
same normalizing order as the other three matrices.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Block Matrix NLA.MI20 Lee.Cost
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {m n k : ℕ} {x y : Input} {d s p : ℝ}

private theorem zero_counts (hd : 0 < d) (hx : x.radius (4*d)) :
    tail x.Q (8*d) = 0 ∧ tail (-x.Q) (8*d) = 0 ∧ tail x.Z (8*d) = 0 ∧
    tail (-linearize x.Q x.Z) (8*d) = 0 := by
  obtain ⟨_, hq, hz⟩ := hx
  refine ⟨tail_zero_of_bound x.hQ (by linarith), tail_zero_of_bound x.hQ.neg
    (by rw [norm_neg]; linarith), tail_zero_of_bound x.hZ.isHermitian (by linarith), ?_⟩
  have hp : 0 < 8*d := by positivity
  rw [tail_schur x hp]
  apply tail_zero_of_bound (x.pencil_hermitian _ _)
  unfold Input.pencil
  refine (norm_add_le _ _).trans ?_
  rw [neg_one_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  have hh : (8*d)⁻¹ * ‖x.Z*x.Z‖ ≤ 4*d := by
    rw [inv_mul_le_iff₀ hp]
    exact (norm_mul_le _ _).trans ((mul_le_mul hz hz (norm_nonneg _) (by positivity)).trans
      (by nlinarith [sq_nonneg d]))
  exact (add_le_add hq hh).trans_eq (by ring)

private theorem compare_traces {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hp : 1 < p) (hp' : p < 2) (hd : 0 < d) (hs : 0 < s) (hn : 0 < n) (hk : 0 < k)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hca : (Fintype.card ι : ℝ) ≤ 2*n) (hcb : (Fintype.card κ : ℝ) ≤ 2*k)
    (hA : tail A (8*d) = 0) (hB : tail B (8*d) = 0)
    (h₁ : TailLe A B n k d s) (h₂ : TailLe B A k n d s) :
    |posTrace p A - ((n:ℝ)/k) * posTrace p B| ≤ 1200 * s * ((n:ℝ) * d^p) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hθ : 0 ≤ 12*s := by positivity
  have hf := posTrace_le_of_tail ha hb hd hθ hp hp' hn' hk' hca hA hB h₁
  have hr := posTrace_le_of_tail hb ha hd hθ hp hp' hk' hn' hcb hB hA h₂
  have he : |posTrace p A / n - posTrace p B / k| ≤ 100 * (12*s) * d^p :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc
    _ = |(n:ℝ) * (posTrace p A / n - posTrace p B / k)| := by
      rw [mul_sub, mul_div_cancel₀ _ hn'.ne', ← mul_div_assoc, div_mul_eq_mul_div]
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos hn']
      exact (mul_le_mul_of_nonneg_left he hn'.le).trans_eq (by ring)

private theorem gap_error {a b c f w r : ℝ} (hm : 2 ≤ m) (hp : 1 < p)
    (ha : |a - w*c| ≤ r) (hb : |b - w*f| ≤ r) :
    |(((m:ℝ)-1) ^ (1-p) * a - b) - w*(((m:ℝ)-1) ^ (1-p) * c - f)| ≤ 2*r := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  let z := ((m:ℝ)-1) ^ (1-p)
  have hz : 0 ≤ z := Real.rpow_nonneg (by linarith) _
  have hz' : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  change |(z*a - b) - w*(z*c - f)| ≤ 2*r
  rw [show (z*a - b) - w*(z*c - f) = z*(a - w*c) - (b - w*f) by ring, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ hb)
  rw [abs_mul, abs_of_nonneg hz]
  exact (mul_le_of_le_one_left (abs_nonneg _) hz').trans ha

/-- Aggregate all four power sums with the same scaling factor. -/
theorem close_of_pencils (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1)
    (hn : 0 < x.n) (hk : 0 < y.n) (hx : x.radius (4*d)) (hy : y.radius (4*d))
    (hf : PencilLe x y d s) (hr : PencilLe y x d s) :
    (x.triple m p).Close ((y.triple m p).scale ((x.n:ℝ)/y.n))
      (2400 * s * ((x.n:ℝ)*d^p)) := by
  have hc (j : ℕ) : (Fintype.card (Fin j) : ℝ) ≤ 2*j := by simp [two_mul]
  have hc' (j : ℕ) : (Fintype.card (Fin j ⊕ Fin j) : ℝ) ≤ 2*j := by simp [two_mul]
  obtain ⟨hq,hq',hz,hb⟩ := zero_counts hd hx
  obtain ⟨hqy,hqy',hzy,hby⟩ := zero_counts hd hy
  have aq := compare_traces hp hp' hd hs hn hk x.hQ y.hQ (hc _) (hc _)
    hq hqy (hf.q hd hs hs') (hr.q hd hs hs')
  have an := compare_traces hp hp' hd hs hn hk x.hQ.neg y.hQ.neg (hc _) (hc _)
    hq' hqy' (hf.neg_q hd hs hs') (hr.neg_q hd hs hs')
  have az := compare_traces hp hp' hd hs hn hk x.hZ.isHermitian y.hZ.isHermitian (hc _) (hc _)
    hz hzy (hf.z hd hs hs') (hr.z hd hs hs')
  have ab := compare_traces hp hp' hd hs hn hk (hermitian x.hQ x.Z).neg (hermitian y.hQ y.Z).neg
    (hc' _) (hc' _) hb hby (hf.block hd hs hs') (hr.block hd hs hs')
  rw [posTrace_neg_eq, posTrace_neg_eq] at an ab
  rw [posTrace_of_psd x.hZ (zero_lt_one.trans hp), posTrace_of_psd y.hZ (zero_lt_one.trans hp)] at az
  have hu : 1200*s*((x.n:ℝ)*d^p) ≤ 2400*s*((x.n:ℝ)*d^p) := by gcongr; norm_num
  exact ⟨az.trans hu, ab.trans hu, (gap_error hm hp aq an).trans_eq (by ring)⟩

private theorem scaled_tau_bound {e : ℝ} (hm : 2 ≤ m) (he : 0 < e) (he' : e < 1) :
    tau m e / 10^8 ≤ 1/2 := by
  have hh : ((2 : ℝ) ^ (4 * bandwidth m e))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hl := mul_le_mul_of_nonneg_right hh (nu_pos hm he).le
  unfold tau
  linarith [nu_le hm he']

/-- The uniform directional approximation of pencils implies the required
small-order approximation of all three trace coordinates. -/
theorem threeTraces_of_approx (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (hyp : PencilApproximation) : ThreeTraces m p := by
  intro e he he' x d hx
  rcases Nat.eq_zero_or_pos x.n with hn|hn
  · refine ⟨x,1,hn.le.trans (Nat.zero_le _),zero_le_one,?_⟩
    simp [Triple.Close, Triple.scale, hn]
  let s := tau m e / 10^8
  have hs : 0 < s := div_pos (tau_pos hm he) (by norm_num)
  have hs' : s ≤ 1/2 := scaled_tau_bound hm he he'
  obtain ⟨y,hk,hsize,hy,hf,hr⟩ := hyp s hs hs' x d hx hn
  have hsmall : y.n ≤ small m e := by
    unfold small Cost.pencilParameter
    rw [← show 1/s = (10:ℝ)^8 / tau m e from by unfold s; ring]
    exact hsize
  have hd := hx.1
  have hx' : x.radius (4*d) :=
    ⟨by positivity, hx.2.1.trans (by linarith), hx.2.2.trans (by linarith)⟩
  have hu := close_of_pencils hm hp hp' hd hs (by linarith) hn hk hx' hy hf hr
  have hh : 2400 * s * ((x.n:ℝ)*d^p) ≤ tau m e * ((x.n:ℝ)*d^p) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold s
    linarith [tau_pos hm he]
  exact ⟨y,(x.n:ℝ)/y.n,hsmall,by positivity,hu.1.trans hh,hu.2.1.trans hh,hu.2.2.trans hh⟩

end Lee.Cert

import Lee.CertDefs

/-! A finite-order constant bounds every small positive pair, with a
penalty for failure of the scalar constraint. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Pair Lee.Cost
variable {m : ℕ} {e p u v : ℝ} {P N : Multiset ℝ}

def price (m : ℕ) (p e : ℝ) : ℝ := fixed m (cost m e) p ^ p + e

theorem price_pos (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (he : 0 < e) :
    0 < price m p e :=
  add_pos_of_nonneg_of_pos (Real.rpow_nonneg
    (fixed_isLeast (show 1 ≤ m by omega) hp.le hp'.le _).1.1 _) he

theorem on_pair (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (he : 0 < e) (he' : e < 1)
    (h : Model p (block m e + 1) P N u v) (hf : Feasible m p P N) (hv : 0 < v) :
    u ≤ price m p e * v := by
  have ht := Taper.transfer hm hp hp' h hf hv (depth_ge hm he he') (transfer_size hm he he')
  have hk := (pair_bound hm hp hp' h hf hv).trans (Paper.sharp_pow_le_K hm hp hp')
  have hh := (mul_le_mul_of_nonneg_left hk
    (show 0 ≤ 4/(depth m e : ℝ)^2 by positivity)).trans (depth_loss hm he he')
  apply (div_le_iff₀ hv).mp
  unfold price
  linarith

theorem pay (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (he : 0 < e) (he' : e < 1)
    (s : Sample m p (block m e)) {d : ℝ} (hd : 0 < d) (hg : s.g ≤ d) :
    s.u ≤ price m p e * (s.v + d) := by
  have hp0 := zero_lt_one.trans hp
  have hv := (s.data.props hp0).2.2.2.2.2
  let x := d ^ p⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos hd _
  have hx' : x ^ p = d := Real.rpow_inv_rpow hd.le hp0.ne'
  have h := s.data.add (atom_neg hp0 hx)
  rw [add_zero, add_zero, hx'] at h
  have hf : Feasible m p s.P (s.N + {x}) := by
    have hu : mass p {x} = d := by simp [mass, hx']
    rw [Feasible, mass_add, hu]
    rw [Sample.g, gap] at hg
    linarith
  exact on_pair hm hp hp' he he' h hf (add_pos_of_nonneg_of_pos hv hd)

theorem sample_bound (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (he : 0 < e) (he' : e < 1)
    (s : Sample m p (block m e)) :
    s.u ≤ price m p e * (s.v + max s.g 0) := by
  by_contra! h
  have ht := price_pos hm hp hp' he
  let d := (s.u / price m p e - s.v + max s.g 0) / 2
  have hh := (lt_div_iff₀ ht).mpr (by rwa [mul_comm (s.v + max s.g 0)] :
      (s.v + max s.g 0) * price m p e < s.u)
  have hg : max s.g 0 < d := by unfold d; linarith
  have h₁ := pay hm hp hp' he he' s ((le_max_right s.g 0).trans_lt hg)
    ((le_max_left s.g 0).trans hg.le)
  rw [mul_comm, ← div_le_iff₀ ht] at h₁
  unfold d at h₁
  linarith

end Lee.Cert

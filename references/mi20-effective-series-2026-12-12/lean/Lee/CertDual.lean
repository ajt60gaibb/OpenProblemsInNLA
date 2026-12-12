import Lee.CertDefs
import Lee.ScalarSupport

/-!
Scalar duality for a bounded order. Opposite signs of the constraint
can be balanced by scaling two samples and taking their direct sum.
This gives a single supporting multiplier for all samples of half the order.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Pair
variable {m n : ℕ} {p t : ℝ}

private theorem mass_map_left {P : Multiset ℝ} (h : Positive P) (p : ℝ) {a : ℝ} (ha : 0 < a) :
    mass p (P.map fun y => a*y) = a^p * mass p P := by
  have h1 : Positive {a} := by simpa [Positive] using ha
  have h2 : mass p {a} = a^p := by simp [mass]
  simpa only [prod, Multiset.singleton_bind, h2] using mass_prod p h1 h

private theorem scale_sample (hm : 2 ≤ m) (hp : 1 < p) (s : Sample m p n)
    {c : ℝ} (hc : 0 < c) : ∃ w : Sample m p n, w.u = c*s.u ∧ w.v = c*s.v ∧ w.g = c*s.g := by
  have hp0 := zero_lt_one.trans hp
  let a := c ^ p⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have he : a ^ p = c := Real.rpow_inv_rpow hc.le hp0.ne'
  obtain ⟨hP,hN,_⟩ := s.data.props hp0
  refine ⟨⟨_,_,_,_,s.data.scale hp0 ha⟩, ?_, ?_, ?_⟩
  · exact congrArg (· * s.u) he
  · exact congrArg (· * s.v) he
  change gap m p (s.P.map fun y => a*y) (s.N.map fun y => a*y) = c * gap m p s.P s.N
  simp only [gap, mass_expand p (show 0 < m-1 by omega), mass_map_left hP p ha,
    mass_map_left hN p ha, he]
  ring

private theorem add_samples (s w : Sample m p n) :
    ∃ z : Sample m p (n+n), z.u = s.u+w.u ∧ z.v = s.v+w.v ∧ z.g = s.g+w.g := by
  refine ⟨⟨_,_,_,_,s.data.add w.data⟩, rfl, rfl, ?_⟩
  change gap m p (s.P+w.P) (s.N+w.N) = gap m p s.P s.N + gap m p w.P w.N
  simp only [gap, expand_add, mass_add]
  ring

theorem dual (hm : 2 ≤ m) (hp : 1 < p) (ht : 0 ≤ t)
    (h : ∀ s : Sample m p (n+n), s.u ≤ t * (s.v + max s.g 0)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ ∀ s : Sample m p n, s.u ≤ t*s.v + r*s.g := by
  have h1 (s : Sample m p n) : s.u - t*s.v ≤ t * max s.g 0 := by
    have hc : Model p (n+n) s.P s.N s.u s.v := by
      obtain ⟨k,hk,hx⟩ := s.data
      exact ⟨k, hk.trans (Nat.le_add_right _ _), hx⟩
    have h' : s.u ≤ t * (s.v + max s.g 0) := h ⟨s.P,s.N,s.u,s.v,hc⟩
    linarith
  have h2 (i j : Sample m p n) (hi : 0 < i.g) (hj : j.g < 0) :
      (-j.g)*(i.u-t*i.v) + i.g*(j.u-t*j.v) ≤ 0 := by
    obtain ⟨a, au, av, ag⟩ := scale_sample hm hp i (neg_pos.mpr hj)
    obtain ⟨b, bu, bv, bg⟩ := scale_sample hm hp j hi
    obtain ⟨z, zu, zv, zg⟩ := add_samples a b
    have hz : z.g = 0 := by rw [zg, ag, bg]; ring
    have hh := h z
    rw [hz, max_self, add_zero, zu, zv, au, av, bu, bv] at hh
    linarith
  obtain ⟨r, hr, hr', hr''⟩ :=
    support_price (fun s : Sample m p n => s.u - t*s.v) Sample.g ht h1 h2
  exact ⟨r, hr, hr', fun s => sub_le_iff_le_add'.mp (hr'' s)⟩

end Lee.Cert

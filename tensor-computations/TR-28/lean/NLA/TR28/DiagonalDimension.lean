import NLA.TR28.Target

/-! An annihilator dimension argument for the unit diagonal tensor. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

private theorem exists_all_nonzero {q : ℕ} (U : Submodule ℂ (Fin q → ℂ)) (s : Finset (Fin q))
    (hs : ∀ j ∈ s, ∃ v ∈ U, v j ≠ 0) : ∃ v ∈ U, ∀ j ∈ s, v j ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, U.zero_mem, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨u, hu, hus⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    obtain ⟨v, hv, hvj⟩ := hs j (Finset.mem_insert_self _ _)
    let bad := (insert j s).image fun i => -u i / v i
    obtain ⟨c, hc⟩ := bad.exists_notMem
    refine ⟨u + c • v, U.add_mem hu (U.smul_mem c hv), fun i hi => ?_⟩
    change u i + c * v i ≠ 0
    by_cases hvi : v i = 0
    · have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left (fun h => hvj (h ▸ hvi))
      simpa [hvi] using hus i hi'
    · intro hz
      apply hc
      apply Finset.mem_image.mpr
      exact ⟨i, hi, (eq_div_iff hvi).mpr (eq_neg_of_add_eq_zero_right hz) |>.symm⟩

private theorem exists_max_support {q : ℕ} (U : Submodule ℂ (Fin q → ℂ)) :
    ∃ v ∈ U, ∀ i, v i = 0 → ∀ u ∈ U, u i = 0 := by
  classical
  let s : Finset (Fin q) := Finset.univ.filter (fun i => ∃ u ∈ U, u i ≠ 0)
  have hs (i : Fin q) : i ∈ s ↔ ∃ u ∈ U, u i ≠ 0 := by simp [s]
  obtain ⟨v, hv, hvs⟩ := exists_all_nonzero U s (fun i hi => (hs i).mp hi)
  refine ⟨v, hv, fun i hi u hu => ?_⟩
  by_contra h
  exact hvs i ((hs i).mpr ⟨u, hu, h⟩) hi

private def coordinates {q : ℕ} (s : Finset (Fin q)) :
    (Fin q → ℂ) →ₗ[ℂ] (s → ℂ) :=
  { toFun v i := v i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private theorem dim_le_nonzero_positions {q : ℕ} (U : Submodule ℂ (Fin q → ℂ))
    (v : Fin q → ℂ) (hmax : ∀ i, v i = 0 → ∀ u ∈ U, u i = 0) :
    Module.finrank ℂ U ≤ (Finset.univ.filter fun i => v i ≠ 0).card := by
  let s : Finset (Fin q) := Finset.univ.filter (fun i => v i ≠ 0)
  let f := (coordinates s).comp U.subtype
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext j
    by_cases hv : v j = 0
    · exact (hmax j hv x x.property).trans (hmax j hv y y.property).symm
    · let a : s := ⟨j, by simp [s, hv]⟩
      exact congrFun hxy a
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hd
  exact hd

private def multiplyBy {q : ℕ} (w : Fin q → ℂ) : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) :=
  { toFun v i := w i * v i
    map_add' x y := by ext i; exact mul_add _ _ _
    map_smul' c v := by ext i; change w i * (c * v i) = c * (w i * v i); ring }

private def bilinearDual {q : ℕ} : (Fin q → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin q → ℂ) :=
  { toFun u :=
      { toFun v := ∑ i, u i * v i
        map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
        map_smul' c v := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring) }
    map_add' u v := by ext w; simp [add_mul, Finset.sum_add_distrib]
    map_smul' c u := by
      ext v
      simp [mul_assoc, Finset.mul_sum] }

private theorem bilinearDual_injective (q : ℕ) : Function.Injective (bilinearDual (q := q)) := by
  intro u v h
  funext i
  have hi := congrArg (fun f : Module.Dual ℂ (Fin q → ℂ) => f (Pi.single i 1)) h
  simpa [bilinearDual, Pi.single_apply, mul_ite] using hi

/-- A weight with few zero coordinates permits a large pairing on two subspaces. -/
private theorem dim_of_weighted_vanishing {q : ℕ} (U V : Submodule ℂ (Fin q → ℂ))
    (w : Fin q → ℂ) (h : ∀ u ∈ U, ∀ v ∈ V, (∑ i, w i * u i * v i) = 0) :
    Module.finrank ℂ U + Module.finrank ℂ V ≤
      q + (Finset.univ.filter fun i => w i = 0).card := by
  classical
  let z : Finset (Fin q) := Finset.univ.filter fun i => w i = 0
  let F := (multiplyBy w).comp U.subtype
  let R : LinearMap.ker F →ₗ[ℂ] (z → ℂ) :=
    (coordinates z).comp (U.subtype.comp (LinearMap.ker F).subtype)
  have hR : Function.Injective R := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : w i = 0
    · exact congrFun hxy ⟨i, by simp [z, hi]⟩
    · have hx := congrFun (LinearMap.mem_ker.mp x.property) i
      have hy := congrFun (LinearMap.mem_ker.mp y.property) i
      change w i * (x.val.val i) = 0 at hx
      change w i * (y.val.val i) = 0 at hy
      exact ((mul_eq_zero.mp hx).resolve_left hi).trans ((mul_eq_zero.mp hy).resolve_left hi).symm
  have hker : Module.finrank ℂ (LinearMap.ker F) ≤ z.card := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_injective hR
  let D : (LinearMap.range F) →ₗ[ℂ] V.dualAnnihilator :=
    (bilinearDual.comp (LinearMap.range F).subtype).codRestrict V.dualAnnihilator (by
      intro u
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp u.property
      change bilinearDual (u : Fin q → ℂ) v = 0
      rw [← hx]
      exact h x x.property v hv)
  have hD : Function.Injective D := by
    intro x y hxy
    apply Subtype.ext
    exact bilinearDual_injective q (congrArg Subtype.val hxy)
  have hdim := LinearMap.finrank_le_finrank_of_injective hD
  have hnull := LinearMap.finrank_range_add_finrank_ker F
  have hperp := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hperp
  change Module.finrank ℂ U + Module.finrank ℂ V ≤ q + z.card
  omega

/-- A vanishing diagonal contraction forces the sum of codimensions to be large. -/
theorem diagonal_dimension_bound {k q : ℕ} (hk : 2 ≤ k)
    (U : Fin k → Submodule ℂ (Fin q → ℂ)) (c : Fin k → ℕ)
    (hc : ∀ i, q ≤ Module.finrank ℂ (U i) + c i)
    (hv : ∀ v : Fin k → Fin q → ℂ, (∀ i, v i ∈ U i) → (∑ a, ∏ i, v i a) = 0) :
    q ≤ ∑ i, c i := by
  classical
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hba : b ≠ a := by intro h; have := congrArg Fin.val h; contradiction
  let B := (Finset.univ.erase a).erase b
  choose v hmem hmax using fun i => exists_max_support (U i)
  let w (j : Fin q) := ∏ i ∈ B, v i j
  have hzero (i : Fin k) : (Finset.univ.filter fun j => v i j = 0).card ≤ c i := by
    have hdim := dim_le_nonzero_positions (U i) (v i) (hmax i)
    have hcards := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
      (p := fun j => v i j = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hcards
    change (Finset.univ.filter fun j => v i j = 0).card +
      (Finset.univ.filter fun j => v i j ≠ 0).card = q at hcards
    have hi := hc i
    omega
  have hcount : (Finset.univ.filter fun j => w j = 0).card ≤ ∑ i ∈ B, c i := by
    calc
      _ ≤ (B.biUnion fun i => Finset.univ.filter fun j => v i j = 0).card := by
        apply Finset.card_le_card
        intro j hj
        have hp : (∏ i ∈ B, v i j) = 0 := (Finset.mem_filter.mp hj).2
        obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.mp hp
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hz⟩⟩
      _ ≤ ∑ i ∈ B, (Finset.univ.filter fun j => v i j = 0).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hzero i)
  have hpair : ∀ x ∈ U a, ∀ y ∈ U b, (∑ j, w j * x j * y j) = 0 := by
    intro x hx y hy
    let z (i : Fin k) := if i = a then x else if i = b then y else v i
    have hz (i : Fin k) : z i ∈ U i := by
      by_cases hi : i = a
      · subst i; simp [z, hx]
      by_cases hj : i = b
      · subst i; simp [z, hba, hy]
      · simp [z, hi, hj, hmem i]
    have hprod (j : Fin q) : (∏ i, z i j) = w j * x j * y j := by
      have ha : a ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ a
      have hb : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
        Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb]
      have hbprod : (∏ i ∈ B, z i j) = w j := by
        apply Finset.prod_congr rfl
        intro i hi
        have hh := Finset.mem_erase.mp hi
        simp [z, hh.1, (Finset.mem_erase.mp hh.2).1]
      rw [show (Finset.univ.erase a).erase b = B from rfl, hbprod]
      simp [z, hba]
      ring
    simpa only [hprod] using hv z hz
  have hdim := dim_of_weighted_vanishing (U a) (U b) w hpair
  have hsum : (∑ i, c i) = c a + c b + ∑ i ∈ B, c i := by
    have hb : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
      Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb]
    simp [B, add_assoc]
  rw [hsum]
  have ha := hc a
  have hb := hc b
  omega

end NLA.TR28

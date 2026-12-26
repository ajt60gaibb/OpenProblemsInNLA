import NLA.TR23.ThreeRank

namespace NLA.TR23.ThreeRank

open scoped BigOperators

noncomputable section

abbrev Tags (k l : ℕ) := ↥(Finset.powersetCard l (Finset.univ : Finset (Fin (k+l))))

theorem tags_card (k l : ℕ) : Fintype.card (Tags k l) = (k+l).choose l := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

def rightPositions {k l : ℕ} (S : Tags k l) : ↥S.val ≃ Fin l :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (Finset.mem_powersetCard.mp S.property).2)

def leftPositions {k l : ℕ} (S : Tags k l) : ↥(S.valᶜ) ≃ Fin k :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp S.property).2,
      Nat.add_sub_cancel])

def taggedWord {A B : Type*} {k l : ℕ} (S : Tags k l) (x : Fin k → A) (u : Fin l → B) :
    Fin (k+l) → A ⊕ B :=
  fun i => if hi : i ∈ S.val then .inr (u (rightPositions S ⟨i,hi⟩))
    else .inl (x (leftPositions S ⟨i,Finset.mem_compl.mpr hi⟩))

private theorem taggedWord_same {A B : Type*} (T : Tensor3 A) (U : Tensor3 B)
    {k l : ℕ} (S : Tags k l) (x y z : Fin k → A) (a b c : Fin l → B) :
    power (directSum T U) (k+l) (taggedWord S x a) (taggedWord S y b) (taggedWord S z c) =
      power T k x y z * power U l a b c := by
  let f (i : Fin (k+l)) := directSum T U (taggedWord S x a i) (taggedWord S y b i) (taggedWord S z c i)
  have hL (i : ↥(S.valᶜ)) :
      f i = T (x (leftPositions S i)) (y (leftPositions S i)) (z (leftPositions S i)) := by
    have hi := Finset.mem_compl.mp i.property
    simp [f,taggedWord,hi,directSum]
  have hR (i : ↥S.val) :
      f i = U (a (rightPositions S i)) (b (rightPositions S i)) (c (rightPositions S i)) := by
    simp [f,taggedWord,i.property,directSum]
  change (∏ i, f i) = _
  have hleft : (∏ i ∈ S.valᶜ, f i) = power T k x y z := by
    rw [Finset.prod_subtype (p := fun i => i ∈ S.valᶜ) (S.valᶜ) (fun _ => Iff.rfl) f]
    simp_rw [hL]
    exact (leftPositions S).prod_comp (fun i => T (x i) (y i) (z i))
  have hright : (∏ i ∈ S.val, f i) = power U l a b c := by
    rw [Finset.prod_subtype (p := fun i => i ∈ S.val) S.val (fun _ => Iff.rfl) f]
    simp_rw [hR]
    exact (rightPositions S).prod_comp (fun i => U (a i) (b i) (c i))
  rw [← Finset.union_compl S.val, Finset.prod_union (by exact disjoint_compl_right),
    mul_comm, hleft, hright]

private theorem zero_of_tag_ne_first_two {A B : Type*} (T : Tensor3 A) (U : Tensor3 B)
    {k l : ℕ} {S V W : Tags k l} (hSV : S ≠ V)
    (x y z : Fin k → A) (a b c : Fin l → B) :
    power (directSum T U) (k+l) (taggedWord S x a) (taggedWord V y b) (taggedWord W z c) = 0 := by
  classical
  have hne : ¬ ∀ i, i ∈ S.val ↔ i ∈ V.val := fun hi => hSV (Subtype.ext (Finset.ext hi))
  obtain ⟨i,hi⟩ := not_forall.mp hne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases hs : i ∈ S.val <;> by_cases hv : i ∈ V.val <;> by_cases hw : i ∈ W.val <;>
    simp_all [taggedWord,directSum]

private theorem zero_of_tag_ne_last_two {A B : Type*} (T : Tensor3 A) (U : Tensor3 B)
    {k l : ℕ} {S V W : Tags k l} (hVW : V ≠ W)
    (x y z : Fin k → A) (a b c : Fin l → B) :
    power (directSum T U) (k+l) (taggedWord S x a) (taggedWord V y b) (taggedWord W z c) = 0 := by
  classical
  have hne : ¬ ∀ i, i ∈ V.val ↔ i ∈ W.val := fun hi => hVW (Subtype.ext (Finset.ext hi))
  obtain ⟨i,hi⟩ := not_forall.mp hne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases hs : i ∈ S.val <;> by_cases hv : i ∈ V.val <;> by_cases hw : i ∈ W.val <;>
    simp_all [taggedWord,directSum]

/-- Every tag chooses which copies use the auxiliary diagonal restriction.
Distinct patterns have disjoint coordinates and give no mixed coefficient. -/
theorem rank_tagged_power {A B : Type*} {T : Tensor3 A} {U : Tensor3 B} {k l r cost : ℕ}
    (h : RankLE (power (directSum T U) (k+l)) cost)
    (f g j : Fin r → Fin l → B)
    (hr : ∀ i m n, power U l (f i) (g m) (j n) = diagonal (Fin r) i m n) :
    RankLE (fun u v w : Fin ((k+l).choose l * r) × (Fin k → A) =>
      diagonal (Fin ((k+l).choose l * r)) u.1 v.1 w.1 * power T k u.2 v.2 w.2) cost := by
  let e : Fin ((k+l).choose l * r) ≃ Tags k l × Fin r :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, tags_card, Fintype.card_fin])).symm
  let u (a : Fin ((k+l).choose l * r) × (Fin k → A)) := taggedWord (e a.1).1 a.2 (f (e a.1).2)
  let v (a : Fin ((k+l).choose l * r) × (Fin k → A)) := taggedWord (e a.1).1 a.2 (g (e a.1).2)
  let w (a : Fin ((k+l).choose l * r) × (Fin k → A)) := taggedWord (e a.1).1 a.2 (j (e a.1).2)
  convert rank_precomp h u v w using 1
  funext a b c
  by_cases hab : (e a.1).1 = (e b.1).1
  · by_cases hbc : (e b.1).1 = (e c.1).1
    · simp only [u,v,w,← hab,← hbc,taggedWord_same, hr]
      have h₁ : (e a.1).2 = (e b.1).2 ↔ a.1 = b.1 :=
        ⟨fun hh => e.injective (Prod.ext hab hh), fun hh => congrArg (fun q => (e q).2) hh⟩
      have h₂ : (e b.1).2 = (e c.1).2 ↔ b.1 = c.1 :=
        ⟨fun hh => e.injective (Prod.ext hbc hh), fun hh => congrArg (fun q => (e q).2) hh⟩
      simp [diagonal,h₁,h₂,mul_comm]
    · have hne : b.1 ≠ c.1 := fun he => hbc (congrArg (fun q => (e q).1) he)
      simp [diagonal, hne, u,v,w,zero_of_tag_ne_last_two _ _ hbc]
  · have hne : a.1 ≠ b.1 := fun he => hab (congrArg (fun q => (e q).1) he)
    simp [diagonal, hne, u,v,w,zero_of_tag_ne_first_two _ _ hab]

end

end NLA.TR23.ThreeRank

import NLA.TR23.RankBasics

namespace NLA.TR23.ThreeRank

open scoped BigOperators

noncomputable section

abbrev Tensor3 (A : Type*) := A → A → A → ℂ

def RankLE {A : Type*} (T : Tensor3 A) (r : ℕ) : Prop :=
  ∃ a b c : Fin r → A → ℂ, ∀ x y z, T x y z = ∑ j, a j x * b j y * c j z

theorem rank_of_summands {A I : Type*} [Fintype I] (a b c : I → A → ℂ) :
    RankLE (fun x y z => ∑ i, a i x * b i y * c i z) (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  refine ⟨a ∘ e, b ∘ e, c ∘ e, fun _ _ _ => ?_⟩
  exact (e.sum_comp _).symm

theorem rank_of_scaled_sum {A I : Type*} [Fintype I] {T : I → Tensor3 A} {r : ℕ}
    (h : ∀ i, RankLE (T i) r) (c : I → ℂ) :
    RankLE (fun x y z => ∑ i, c i * T i x y z) (Fintype.card I * r) := by
  choose a b d he using h
  let aa (p : I × Fin r) (x : A) := c p.1 * a p.1 p.2 x
  let bb (p : I × Fin r) := b p.1 p.2
  let dd (p : I × Fin r) := d p.1 p.2
  have hm (x y z : A) : (∑ i, c i * T i x y z) = ∑ p, aa p x * bb p y * dd p z := by
    simp only [Fintype.sum_prod_type, he, Finset.mul_sum, aa, bb, dd, mul_assoc]
  have hc := rank_of_summands aa bb dd
  simpa only [Fintype.card_prod, Fintype.card_fin, ← hm] using hc

theorem rank_product {A B : Type*} {T : Tensor3 A} {U : Tensor3 B} {r s : ℕ}
    (hT : RankLE T r) (hU : RankLE U s) :
    RankLE (fun x y z : A × B => T x.1 y.1 z.1 * U x.2 y.2 z.2) (r*s) := by
  obtain ⟨a,b,c,ha⟩ := hT
  obtain ⟨d,e,f,hd⟩ := hU
  let aa (p : Fin r × Fin s) (x : A × B) := a p.1 x.1 * d p.2 x.2
  let bb (p : Fin r × Fin s) (x : A × B) := b p.1 x.1 * e p.2 x.2
  let cc (p : Fin r × Fin s) (x : A × B) := c p.1 x.1 * f p.2 x.2
  have hm (x y z : A × B) : T x.1 y.1 z.1 * U x.2 y.2 z.2 = ∑ p, aa p x * bb p y * cc p z := by
    rw [ha, hd, Finset.sum_mul, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [aa,bb,cc]
    ring
  simpa only [Fintype.card_prod, Fintype.card_fin, ← hm] using rank_of_summands aa bb cc

theorem rank_precomp {A B : Type*} {T : Tensor3 A} {r : ℕ} (h : RankLE T r)
    (a b c : B → A) : RankLE (fun x y z => T (a x) (b y) (c z)) r := by
  obtain ⟨u,v,w,he⟩ := h
  exact ⟨fun i => u i ∘ a, fun i => v i ∘ b, fun i => w i ∘ c, fun _ _ _ => he _ _ _⟩

def power {A : Type*} (T : Tensor3 A) (N : ℕ) : Tensor3 (Fin N → A) :=
  fun x y z => ∏ j, T (x j) (y j) (z j)

theorem power_rank_le {A : Type*} {T : Tensor3 A} {r : ℕ} (h : RankLE T r) (N : ℕ) :
    RankLE (power T N) (r^N) := by
  obtain ⟨a,b,c,he⟩ := h
  let aa (p : Fin N → Fin r) (u : Fin N → A) := ∏ i, a (p i) (u i)
  let bb (p : Fin N → Fin r) (u : Fin N → A) := ∏ i, b (p i) (u i)
  let cc (p : Fin N → Fin r) (u : Fin N → A) := ∏ i, c (p i) (u i)
  have hm (x y z : Fin N → A) : power T N x y z = ∑ p, aa p x * bb p y * cc p z := by
    simp only [power, he, Fintype.prod_sum, aa, bb, cc, Finset.prod_mul_distrib]
  simpa only [Fintype.card_fun, Fintype.card_fin, ← hm] using rank_of_summands aa bb cc

def scale {A : Type*} (c : ℂ) (T : Tensor3 A) : Tensor3 A := fun x y z => c * T x y z

theorem rank_scale {A : Type*} {c : ℂ} {T : Tensor3 A} {r : ℕ} (h : RankLE T r) :
    RankLE (scale c T) r := by
  obtain ⟨a,b,d,he⟩ := h
  refine ⟨fun j x => c * a j x, b,d,fun x y z => ?_⟩
  simp only [scale, he, Finset.mul_sum, mul_assoc]

def directSum {A B : Type*} (T : Tensor3 A) (U : Tensor3 B) : Tensor3 (A ⊕ B)
  | .inl a, .inl b, .inl c => T a b c
  | .inr a, .inr b, .inr c => U a b c
  | _, _, _ => 0

private def addZeros {A B : Type*} (f : A → ℂ) : A ⊕ B → ℂ := Sum.elim f (fun _ => 0)

theorem rank_directSum {A B : Type*} {T : Tensor3 A} {U : Tensor3 B} {r s : ℕ}
    (hT : RankLE T r) (hU : RankLE U s) : RankLE (directSum T U) (r+s) := by
  obtain ⟨a,b,c,ha⟩ := hT
  obtain ⟨d,e,f,hd⟩ := hU
  let aa (p : Fin r ⊕ Fin s) : A ⊕ B → ℂ :=
    p.elim (fun i => addZeros (a i)) fun j => Sum.elim (fun _ => 0) (d j)
  let bb (p : Fin r ⊕ Fin s) : A ⊕ B → ℂ :=
    p.elim (fun i => addZeros (b i)) fun j => Sum.elim (fun _ => 0) (e j)
  let cc (p : Fin r ⊕ Fin s) : A ⊕ B → ℂ :=
    p.elim (fun i => addZeros (c i)) fun j => Sum.elim (fun _ => 0) (f j)
  have hm (x y z : A ⊕ B) : directSum T U x y z = ∑ p, aa p x * bb p y * cc p z := by
    cases x <;> cases y <;> cases z <;> simp [directSum, aa,bb,cc,addZeros,Fintype.sum_sum_type,ha,hd]
  simpa only [Fintype.card_sum, Fintype.card_fin, ← hm] using rank_of_summands aa bb cc

def diagonal (A : Type*) [DecidableEq A] : Tensor3 A :=
  fun a b c => if a = b ∧ b = c then 1 else 0

theorem rank_diagonal (A : Type*) [Fintype A] [DecidableEq A] :
    RankLE (diagonal A) (Fintype.card A) := by
  let v (i x : A) : ℂ := if i = x then 1 else 0
  have hm (x y z : A) : diagonal A x y z = ∑ i : A, v i x * v i y * v i z := by
    by_cases hxy : x = y
    · subst y
      by_cases hyz : x = z
      · subst z
        simp [diagonal, v, mul_ite, ← ite_and]
      · simp only [diagonal, true_and, if_neg hyz]
        symm
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i = x
        · subst i
          simp [v, hyz]
        · simp [v, hi]
    · simp only [diagonal, hxy, false_and, if_false]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = x
      · subst i
        simp [v, hxy]
      · simp [v, hi]
  simpa only [← hm] using rank_of_summands v v v

def contract {A B : Type*} [Fintype A] (M : B → A → ℂ) (T : Tensor3 A) : Tensor3 B :=
  fun x y z => ∑ i, ∑ j, ∑ k, T i j k * M x i * M y j * M z k

theorem rank_contract {A B : Type*} [Fintype A] {T : Tensor3 A} {r : ℕ} (h : RankLE T r)
    (M : B → A → ℂ) : RankLE (contract M T) r := by
  obtain ⟨a,b,c,he⟩ := h
  let aa (l : Fin r) (x : B) := ∑ i : A, a l i * M x i
  let bb (l : Fin r) (x : B) := ∑ i : A, b l i * M x i
  let cc (l : Fin r) (x : B) := ∑ i : A, c l i * M x i
  refine ⟨aa,bb,cc,fun x y z => ?_⟩
  simp only [contract, he, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset (Fin r)))]
  apply Finset.sum_congr rfl
  intro l _
  unfold aa bb cc
  rw [mul_assoc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem power_contract {A B : Type*} [Fintype A] (M : B → A → ℂ)
    (T : Tensor3 A) (N : ℕ) :
    power (contract M T) N =
      contract (fun x i => ∏ j, M (x j) (i j)) (power T N) := by
  ext x y z
  simp only [power, contract, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem power_scale {A : Type*} (c : ℂ) (T : Tensor3 A) (N : ℕ) :
    power (scale c T) N = scale (c ^ N) (power T N) := by
  ext x y z
  simp [power, scale, Finset.prod_mul_distrib]

end

end NLA.TR23.ThreeRank

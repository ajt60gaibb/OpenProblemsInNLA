import NLA.TR23.C18PartnerCount
import TR28.Isolation

/-! Finite averaging and isolation in the full C18 support. The double count
uses the same framework as the repository's TR-28 formalization. -/

set_option maxRecDepth 100000

noncomputable section

namespace NLA.TR23.C18

open scoped BigOperators
open _root_.TR23.Exchange

variable {K : Type} [Field K] [Fintype K]

local instance {N : ℕ} : DecidableEq (Edge N) := Classical.decEq _

private abbrev Sample (K : Type) (N : ℕ) := TR28.HashSample K 2 N

private def localFilters {N : ℕ}
    (B : Finset K) (s : Sample K N) (i : Fin 3) : Finset (Fin N → Coord) := by
  classical
  exact Finset.univ.filter (fun w =>
    TR28.hashAt s (fun _ t => (tightWeight (w t) : K)) i ∈ B)

omit [Fintype K] in
private theorem filtered_word_iff {N : ℕ}
    (B : Finset K) (s : Sample K N) (I : Columns N) (i : Fin 3) :
    wordEdge I i ∈ localFilters B s i ↔ TR28.hashAt s (fieldEdge I) i ∈ B := by
  classical
  unfold localFilters
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private theorem mem_restrictSupport_iff {N : ℕ}
    (E : Finset (Edge N)) (L : Fin 3 → Finset (Fin N → Coord))
    (x : Edge N) :
    x ∈ _root_.TR28.restrictSupport E L ↔ x ∈ E ∧ ∀ i, x i ∈ L i := by
  classical
  simp [_root_.TR28.restrictSupport]

private theorem word_survives_iff {N : ℕ}
    (B : Finset K) (s : Sample K N) (I : Columns N) :
    wordEdge I ∈ _root_.TR28.restrictSupport (fullSupport N) (localFilters B s) ↔
      s ∈ TR28.liveSamples B (fieldEdge I) := by
  classical
  rw [mem_restrictSupport_iff]
  constructor
  · rintro ⟨_, hf⟩
    exact TR28.mem_liveSamples.mpr (fun i => (filtered_word_iff B s I i).mp (hf i))
  · intro h
    exact ⟨Finset.mem_image.mpr ⟨I, Finset.mem_univ _, rfl⟩,
      fun i => (filtered_word_iff B s I i).mpr (TR28.mem_liveSamples.mp h i)⟩

private theorem survivors_eq_image [DecidableEq K] {t : ℕ}
    (B : Finset K) (s : Sample K (Fintype.card Letter * t)) :
    _root_.TR28.survivingCandidates (fullSupport _) (candidateEdges t) (localFilters B s) =
      ((TR28.balancedSet Letter t).filter (fun I => s ∈ TR28.liveSamples B (fieldEdge I))).image
        wordEdge := by
  classical
  ext w
  simp only [_root_.TR28.survivingCandidates, Finset.mem_inter, candidateEdges, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨I, hI, rfl⟩, hs⟩
    exact ⟨I, ⟨hI, (word_survives_iff B s I).mp hs⟩, rfl⟩
  · rintro ⟨I, ⟨hI, hs⟩, rfl⟩
    exact ⟨⟨I, hI, rfl⟩, (word_survives_iff B s I).mpr hs⟩

private def pairWords {N : ℕ} (p : Columns N × Columns N) :
    Edge N × Edge N :=
  (wordEdge p.1, wordEdge p.2)

private theorem pairWords_injective {N : ℕ} :
    Function.Injective (pairWords (N := N)) := by
  intro p q h
  exact Prod.ext (wordEdge_injective (congrArg Prod.fst h)) (wordEdge_injective (congrArg Prod.snd h))

private theorem mem_orderedCollisions_iff {k : ℕ} {α : Fin k → Type*}
    (E A : Finset (_root_.TR28.SupportEdge k α)) (F : (i : Fin k) → Finset (α i))
    (x : _root_.TR28.SupportEdge k α × _root_.TR28.SupportEdge k α) :
    x ∈ _root_.TR28.orderedCollisions E A F ↔
      (x.1 ∈ _root_.TR28.survivingCandidates E A F ∧ x.2 ∈ _root_.TR28.restrictSupport E F) ∧
      x.1 ≠ x.2 ∧ ∃ i, x.1 i = x.2 i := by
  classical
  unfold _root_.TR28.orderedCollisions
  rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]

private theorem collisions_eq_image [DecidableEq K] {t : ℕ}
    (B : Finset K) (s : Sample K (Fintype.card Letter * t)) :
    _root_.TR28.orderedCollisions (fullSupport _) (candidateEdges t) (localFilters B s) =
      ((potentialPairs t).filter (fun p => s ∈ TR28.liveSamples B (fieldEdge p.1) ∩
        TR28.liveSamples B (fieldEdge p.2))).image pairWords := by
  classical
  ext w
  constructor
  · intro hw
    have hc := (mem_orderedCollisions_iff _ _ _ _).mp hw
    obtain ⟨ha, hsurv⟩ := hc.1
    rw [survivors_eq_image] at ha
    obtain ⟨I, hI', hIeq⟩ := Finset.mem_image.mp ha
    obtain ⟨hI, hi⟩ := Finset.mem_filter.mp hI'
    have hE : w.2 ∈ fullSupport _ := (mem_restrictSupport_iff _ _ _ |>.mp hsurv).1
    obtain ⟨J, _, hJ⟩ := Finset.mem_image.mp hE
    have hj : s ∈ TR28.liveSamples B (fieldEdge J) := (word_survives_iff B s J).mp (hJ.symm ▸ hsurv)
    have hneq : I ≠ J := fun h => hc.2.1 (hIeq.symm.trans (congrArg wordEdge h) |>.trans hJ)
    have hshare : SharesMode I J := by simpa [SharesMode, hIeq, hJ] using hc.2.2
    exact Finset.mem_image.mpr ⟨(I, J),
      Finset.mem_filter.mpr ⟨mem_potentialPairs.mpr ⟨hI, hneq, hshare⟩, Finset.mem_inter.mpr ⟨hi, hj⟩⟩,
      Prod.ext hIeq hJ⟩
  · intro hw
    obtain ⟨⟨I, J⟩, hIJ, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hpair, hlive⟩ := Finset.mem_filter.mp hIJ
    obtain ⟨hI, hneq, hshare⟩ := mem_potentialPairs.mp hpair
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hlive
    apply (mem_orderedCollisions_iff _ _ _ _).mpr
    refine ⟨⟨?_, (word_survives_iff B s J).mpr hj⟩,
      fun hh => hneq (wordEdge_injective hh), hshare⟩
    change wordEdge I ∈ _root_.TR28.survivingCandidates _ _ _
    rw [survivors_eq_image]
    exact Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨hI, hi⟩, rfl⟩

private theorem sum_card_filter_comm {A B : Type*} (s : Finset A) (t : Finset B) (R : A → B → Prop)
    [DecidableRel R] :
    (∑ a ∈ s, (t.filter (R a)).card) = ∑ b ∈ t, (s.filter (fun a => R a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private theorem sum_survivors [DecidableEq K] {t : ℕ}
    (B : Finset K) (hL : (2 : K) ≠ 0)
    (hf : TR28.FieldAverageFree 2 B) :
    (∑ s : Sample K (Fintype.card Letter * t),
      (_root_.TR28.survivingCandidates (fullSupport _) (candidateEdges t) (localFilters B s)).card) =
      (TR28.balancedSet Letter t).card * (B.card * Fintype.card K ^ (Fintype.card Letter * t)) := by
  classical
  simp_rw [survivors_eq_image, Finset.card_image_of_injective _ wordEdge_injective]
  rw [sum_card_filter_comm Finset.univ (TR28.balancedSet Letter t)
    (fun s I => s ∈ TR28.liveSamples B (fieldEdge I))]
  have hc (I : Columns (Fintype.card Letter * t)) :
      (Finset.univ.filter (fun s => s ∈ TR28.liveSamples B (fieldEdge I))).card =
        B.card * Fintype.card K ^ (Fintype.card Letter * t) := by
    have he : Finset.univ.filter (fun s => s ∈ TR28.liveSamples B (fieldEdge I)) =
        TR28.liveSamples B (fieldEdge I) := by ext s; simp
    rw [he]
    exact TR28.liveSamples_card hL hf (fieldEdge_tight I)
  simp_rw [hc]
  simp

private theorem sum_collisions [DecidableEq K] {t : ℕ}
    (B : Finset K) :
    (∑ s : Sample K (Fintype.card Letter * t),
      (_root_.TR28.orderedCollisions (fullSupport _) (candidateEdges t) (localFilters B s)).card) =
        ∑ p ∈ potentialPairs t, (TR28.liveSamples B (fieldEdge p.1) ∩
          TR28.liveSamples B (fieldEdge p.2)).card := by
  classical
  simp_rw [collisions_eq_image, Finset.card_image_of_injective _ pairWords_injective]
  rw [sum_card_filter_comm Finset.univ (potentialPairs t)
    (fun s p => s ∈ TR28.liveSamples B (fieldEdge p.1) ∩ TR28.liveSamples B (fieldEdge p.2))]
  apply Finset.sum_congr rfl
  intro p _
  have he : Finset.univ.filter (fun s => s ∈ TR28.liveSamples B (fieldEdge p.1) ∩
      TR28.liveSamples B (fieldEdge p.2)) =
      TR28.liveSamples B (fieldEdge p.1) ∩ TR28.liveSamples B (fieldEdge p.2) := by ext s; simp
  rw [he]


/-- A coordinate restriction to the literal r-term three-mode diagonal. -/
def CoordinateMatching (N r : ℕ) : Prop :=
  ∃ f₁ f₂ f₃ : Fin r ↪ (Fin N → Coord), ∀ i j k,
    (∏ n, tightCoefficient (f₁ i n) (f₂ j n) (f₃ k n)) =
      if i = j ∧ j = k then 1 else 0

private theorem mem_retainedWords_iff {N : ℕ} (T : Finset (Edge N))
    (i : Fin 3) (w : Fin N → Coord) :
    w ∈ _root_.TR28.retainedWords T i ↔ ∃ x ∈ T, x i = w := by
  classical
  let : DecidableEq (Fin N → Coord) := Classical.decEq _
  unfold _root_.TR28.retainedWords
  rw [Finset.mem_image]

private theorem matching_of_isolated {N : ℕ} (T : Finset (Edge N))
    (he : _root_.TR28.restrictSupport (fullSupport N) (_root_.TR28.retainedWords T) = T)
    (hinj : ∀ i, Set.InjOn (fun w : Edge N => w i) (↑T : Set (Edge N))) :
    CoordinateMatching N T.card := by
  classical
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f (s : Fin 3) : Fin T.card ↪ (Fin N → Coord) :=
    ⟨fun i => (e i).val s,
      fun i j h => e.injective (Subtype.ext (hinj s (e i).property (e j).property h))⟩
  refine ⟨f 0, f 1, f 2, fun i j k => ?_⟩
  let x : Edge N := ![f 0 i, f 1 j, f 2 k]
  change coefficient x = if i = j ∧ j = k then 1 else 0
  by_cases h : i = j ∧ j = k
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    have hx : x = (e i).val := by
      funext s
      fin_cases s <;> rfl
    rw [hx]
    have hmem : (e i).val ∈ _root_.TR28.restrictSupport (fullSupport N)
        (_root_.TR28.retainedWords T) := he.symm ▸ (e i).property
    exact mem_fullSupport.mp ((mem_restrictSupport_iff _ _ _).mp hmem).1
  · rw [if_neg h]
    rcases power_coefficient_zero_or_one x with hx | hx
    · exact hx
    have hT : x ∈ T := by
      rw [← he]
      refine (mem_restrictSupport_iff _ _ _).mpr ⟨mem_fullSupport.mpr hx, fun s => ?_⟩
      apply (mem_retainedWords_iff T s (x s)).mpr
      fin_cases s
      · exact ⟨(e i).val, (e i).property, rfl⟩
      · exact ⟨(e j).val, (e j).property, rfl⟩
      · exact ⟨(e k).val, (e k).property, rfl⟩
    obtain ⟨u, hu⟩ := e.surjective ⟨x, hT⟩
    have hw : (e u).val = x := congrArg Subtype.val hu
    have h0 : u = i := (f 0).injective (congrFun hw 0)
    have h1 : u = j := (f 1).injective (congrFun hw 1)
    have h2 : u = k := (f 2).injective (congrFun hw 2)
    exact (h ⟨h0.symm.trans h1, h1.symm.trans h2⟩).elim

/-- Finite isolation yields a coordinate diagonal and an exact averaging bound. -/
theorem finite_isolation_count [DecidableEq K] (t : ℕ)
    (B : Finset K) (hL : (2 : K) ≠ 0) (hf : TR28.FieldAverageFree 2 B) :
    let N := Fintype.card Letter * t
    ∃ r, CoordinateMatching N r ∧
      (TR28.balancedSet Letter t).card * (B.card * Fintype.card K ^ N) ≤
        Fintype.card K ^ (N + 2) * r +
        ∑ p ∈ potentialPairs t, (TR28.liveSamples B (fieldEdge p.1) ∩
          TR28.liveSamples B (fieldEdge p.2)).card := by
  classical
  let N := Fintype.card Letter * t
  obtain ⟨s, he, hinj, hs⟩ := _root_.TR28.uniform_isolation_extraction 3 (fun _ => Fin N → Coord)
    (fullSupport N) (candidateEdges t) (Sample K N) (localFilters B)
    (by decide) (candidateEdges_subset t)
  let T := _root_.TR28.isolatedCandidates (fullSupport N) (candidateEdges t) (localFilters B s)
  refine ⟨T.card, matching_of_isolated T he hinj, ?_⟩
  rw [sum_survivors B hL hf, sum_collisions B] at hs
  simpa only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add] using hs

end NLA.TR23.C18

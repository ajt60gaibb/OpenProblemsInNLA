import NLA.TR28.Edges
import NLA.TR28.Restriction
import TR28.Isolation

/-! Exact finite averaging and isolation against the entire Dicke support. -/

noncomputable section

namespace NLA.TR28

open scoped BigOperators

variable {K : Type} [Field K] [Fintype K]

/-- View the actual integer-labeled edge over the hashing field. -/
def fieldEdge {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d) (I : Columns d N) :
    Matrix (Fin ((modeCount d - 1) + 1)) (Fin N) K :=
  (edgeMatrix hk I).map (Int.castRingHom K)

private abbrev Sample (K : Type) {n : ℕ} (d : Fin n → ℕ) (N : ℕ) :=
  HashSample K (modeCount d - 1) N

private def localFilters {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (B : Finset K) (s : Sample K d N) (i : Fin (modeCount d)) : Finset (Word n N) := by
  classical
  exact Finset.univ.filter (fun w =>
    hashAt s (fun _ t => (tightLabel d (w t) : K)) ((hashModes hk).symm i) ∈ B)

omit [Fintype K] in
private theorem filtered_word_iff {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (B : Finset K) (s : Sample K d N) (I : Columns d N) (i : Fin (modeCount d)) :
    wordEdge I i ∈ localFilters hk B s i ↔
      hashAt s (fieldEdge hk I) ((hashModes hk).symm i) ∈ B := by
  classical
  have hp : wordEdge I i ∈ localFilters hk B s i ↔
      hashAt s (fun _ t => (tightLabel d (wordEdge I i t) : K)) ((hashModes hk).symm i) ∈ B := by
    simp [localFilters]
  rw [hp]
  unfold hashAt
  have he : (fun t => (tightLabel d (wordEdge I i t) : K)) =
      fieldEdge hk I ((hashModes hk).symm i) := by
    funext t
    change _ = (tightLabel d (wordEdge I ((hashModes hk) ((hashModes hk).symm i)) t) : K)
    simp
  rw [he]

private theorem mem_restrictSupport_iff {n N : ℕ} {d : Fin n → ℕ}
    (E : Finset (TensorIndex (modeCount d) (Word n N))) (L : Fin (modeCount d) → Finset (Word n N))
    (x : TensorIndex (modeCount d) (Word n N)) :
    x ∈ _root_.TR28.restrictSupport E L ↔ x ∈ E ∧ ∀ i, x i ∈ L i := by
  classical
  simp [_root_.TR28.restrictSupport]

private theorem word_survives_iff {n N : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (B : Finset K) (s : Sample K d N) (I : Columns d N) :
    wordEdge I ∈ _root_.TR28.restrictSupport (fullSupport d N) (localFilters hk B s) ↔
      s ∈ liveSamples B (fieldEdge hk I) := by
  classical
  rw [mem_restrictSupport_iff]
  constructor
  · rintro ⟨_, hf⟩
    apply mem_liveSamples.mpr
    intro j
    have h := (filtered_word_iff hk B s I (hashModes hk j)).mp (hf (hashModes hk j))
    simpa using h
  · intro h
    refine ⟨Finset.mem_image.mpr ⟨I, Finset.mem_univ _, rfl⟩, fun i => ?_⟩
    exact (filtered_word_iff hk B s I i).mpr (mem_liveSamples.mp h _)

private theorem survivors_eq_image [DecidableEq K] {n t : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (B : Finset K) (s : Sample K d (Fintype.card (DickeSupport d) * t)) :
    _root_.TR28.survivingCandidates (fullSupport d _) (candidateEdges d t) (localFilters hk B s) =
      ((balancedSet (DickeSupport d) t).filter (fun I => s ∈ liveSamples B (fieldEdge hk I))).image
        wordEdge := by
  classical
  ext w
  simp only [_root_.TR28.survivingCandidates, Finset.mem_inter, candidateEdges, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨I, hI, rfl⟩, hs⟩
    exact ⟨I, ⟨hI, (word_survives_iff hk B s I).mp hs⟩, rfl⟩
  · rintro ⟨I, ⟨hI, hs⟩, rfl⟩
    exact ⟨⟨I, hI, rfl⟩, (word_survives_iff hk B s I).mpr hs⟩

private def pairWords {n N : ℕ} {d : Fin n → ℕ} (p : Columns d N × Columns d N) :
    TensorIndex (modeCount d) (Word n N) × TensorIndex (modeCount d) (Word n N) :=
  (wordEdge p.1, wordEdge p.2)

private theorem pairWords_injective {n N : ℕ} {d : Fin n → ℕ} :
    Function.Injective (pairWords (d := d) (N := N)) := by
  intro p q h
  exact Prod.ext (wordEdge_injective (congrArg Prod.fst h)) (wordEdge_injective (congrArg Prod.snd h))

private theorem mem_orderedCollisions_iff {n N : ℕ} {d : Fin n → ℕ}
    (E A : Finset (TensorIndex (modeCount d) (Word n N)))
    (F : Fin (modeCount d) → Finset (Word n N))
    (x : TensorIndex (modeCount d) (Word n N) × TensorIndex (modeCount d) (Word n N)) :
    x ∈ _root_.TR28.orderedCollisions E A F ↔
      (x.1 ∈ _root_.TR28.survivingCandidates E A F ∧ x.2 ∈ _root_.TR28.restrictSupport E F) ∧
      x.1 ≠ x.2 ∧ ∃ i, x.1 i = x.2 i := by
  classical
  let : DecidableEq (Word n N) := Classical.decEq _
  unfold _root_.TR28.orderedCollisions
  rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]

private theorem collisions_eq_image [DecidableEq K] {n t : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (B : Finset K) (s : Sample K d (Fintype.card (DickeSupport d) * t)) :
    _root_.TR28.orderedCollisions (fullSupport d _) (candidateEdges d t) (localFilters hk B s) =
      ((potentialPairs d t).filter (fun p => s ∈ liveSamples B (fieldEdge hk p.1) ∩
        liveSamples B (fieldEdge hk p.2))).image pairWords := by
  classical
  ext w
  constructor
  · intro hw
    have hc := (mem_orderedCollisions_iff _ _ _ _).mp hw
    obtain ⟨ha, hsurv⟩ := hc.1
    rw [survivors_eq_image] at ha
    obtain ⟨I, hI', hIeq⟩ := Finset.mem_image.mp ha
    obtain ⟨hI, hi⟩ := Finset.mem_filter.mp hI'
    have hE : w.2 ∈ fullSupport d _ := (mem_restrictSupport_iff _ _ _ |>.mp hsurv).1
    obtain ⟨J, _, hJ⟩ := Finset.mem_image.mp hE
    have hj : s ∈ liveSamples B (fieldEdge hk J) := (word_survives_iff hk B s J).mp (hJ.symm ▸ hsurv)
    have hneq : I ≠ J := fun h => hc.2.1 (hIeq.symm.trans (congrArg wordEdge h) |>.trans hJ)
    have hshare : ShareMode I J := by simpa [ShareMode, hIeq, hJ] using hc.2.2
    exact Finset.mem_image.mpr ⟨(I, J),
      Finset.mem_filter.mpr ⟨mem_potentialPairs.mpr ⟨hI, hneq, hshare⟩, Finset.mem_inter.mpr ⟨hi, hj⟩⟩,
      Prod.ext hIeq hJ⟩
  · intro hw
    obtain ⟨⟨I, J⟩, hIJ, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hpair, hlive⟩ := Finset.mem_filter.mp hIJ
    obtain ⟨hI, hneq, hshare⟩ := mem_potentialPairs.mp hpair
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hlive
    apply (mem_orderedCollisions_iff _ _ _ _).mpr
    refine ⟨⟨?_, (word_survives_iff hk B s J).mpr hj⟩,
      fun hh => hneq (wordEdge_injective hh), hshare⟩
    change wordEdge I ∈ _root_.TR28.survivingCandidates _ _ _
    rw [survivors_eq_image]
    exact Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨hI, hi⟩, rfl⟩

private theorem sum_card_filter_comm {A B : Type*} (s : Finset A) (t : Finset B) (R : A → B → Prop)
    [DecidableRel R] :
    (∑ a ∈ s, (t.filter (R a)).card) = ∑ b ∈ t, (s.filter (fun a => R a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private theorem sum_survivors [DecidableEq K] {n t : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (B : Finset K) (hL : ((modeCount d - 1 : ℕ) : K) ≠ 0)
    (hf : FieldAverageFree (modeCount d - 1) B) :
    (∑ s : Sample K d (Fintype.card (DickeSupport d) * t),
      (_root_.TR28.survivingCandidates (fullSupport d _) (candidateEdges d t) (localFilters hk B s)).card) =
      (balancedSet (DickeSupport d) t).card * (B.card * Fintype.card K ^ (Fintype.card (DickeSupport d) * t)) := by
  classical
  simp_rw [survivors_eq_image, Finset.card_image_of_injective _ wordEdge_injective]
  rw [sum_card_filter_comm Finset.univ (balancedSet (DickeSupport d) t)
    (fun s I => s ∈ liveSamples B (fieldEdge hk I))]
  have hc (I : Columns d (Fintype.card (DickeSupport d) * t)) :
      (Finset.univ.filter (fun s => s ∈ liveSamples B (fieldEdge hk I))).card =
        B.card * Fintype.card K ^ (Fintype.card (DickeSupport d) * t) := by
    have he : Finset.univ.filter (fun s => s ∈ liveSamples B (fieldEdge hk I)) =
        liveSamples B (fieldEdge hk I) := by ext s; simp
    rw [he]
    exact liveSamples_card hL hf (edgeMatrix_cast_tight hk I)
  simp_rw [hc]
  simp

private theorem sum_collisions [DecidableEq K] {n t : ℕ} {d : Fin n → ℕ} (hk : 0 < modeCount d)
    (B : Finset K) :
    (∑ s : Sample K d (Fintype.card (DickeSupport d) * t),
      (_root_.TR28.orderedCollisions (fullSupport d _) (candidateEdges d t) (localFilters hk B s)).card) =
        ∑ p ∈ potentialPairs d t, (liveSamples B (fieldEdge hk p.1) ∩
          liveSamples B (fieldEdge hk p.2)).card := by
  classical
  simp_rw [collisions_eq_image, Finset.card_image_of_injective _ pairWords_injective]
  rw [sum_card_filter_comm Finset.univ (potentialPairs d t)
    (fun s p => s ∈ liveSamples B (fieldEdge hk p.1) ∩ liveSamples B (fieldEdge hk p.2))]
  apply Finset.sum_congr rfl
  intro p _
  have he : Finset.univ.filter (fun s => s ∈ liveSamples B (fieldEdge hk p.1) ∩
      liveSamples B (fieldEdge hk p.2)) =
      liveSamples B (fieldEdge hk p.1) ∩ liveSamples B (fieldEdge hk p.2) := by ext s; simp
  rw [he]

private theorem mem_retainedWords_iff {n N : ℕ} {d : Fin n → ℕ}
    (T : Finset (TensorIndex (modeCount d) (Word n N)))
    (i : Fin (modeCount d)) (w : Word n N) :
    w ∈ _root_.TR28.retainedWords T i ↔ ∃ x ∈ T, x i = w := by
  classical
  let : DecidableEq (Word n N) := Classical.decEq _
  unfold _root_.TR28.retainedWords
  rw [Finset.mem_image]

omit [Fintype K] in
private theorem restriction_of_isolated {n t : ℕ} {d : Fin n → ℕ}
    (hk : 0 < modeCount d) (B : Finset K) (s : Sample K d (Fintype.card (DickeSupport d) * t))
    (he : _root_.TR28.restrictSupport (fullSupport d _) (_root_.TR28.retainedWords
        (_root_.TR28.isolatedCandidates (fullSupport d _) (candidateEdges d t) (localFilters hk B s))) =
      _root_.TR28.isolatedCandidates (fullSupport d _) (candidateEdges d t) (localFilters hk B s))
    (hinj : ∀ i, Set.InjOn (fun w : TensorIndex (modeCount d)
        (Word n (Fintype.card (DickeSupport d) * t)) => w i)
      (↑(_root_.TR28.isolatedCandidates (fullSupport d _) (candidateEdges d t) (localFilters hk B s)) :
        Set _)) :
    CanRestrict d (Fintype.card (DickeSupport d) * t)
      (_root_.TR28.isolatedCandidates (fullSupport d _) (candidateEdges d t) (localFilters hk B s)).card := by
  classical
  let T := _root_.TR28.isolatedCandidates (fullSupport d _) (candidateEdges d t) (localFilters hk B s)
  have ht : _root_.TR28.restrictSupport (fullSupport d _) (_root_.TR28.retainedWords T) = T := he
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  refine canRestrict_of_matching ⟨0, hk⟩ (fun a => (e a).val) (fun i a b hab => ?_) (fun a => ?_) ?_
  · exact e.injective (Subtype.ext (hinj i (e a).property (e b).property hab))
  · have hm : (e a).val ∈ _root_.TR28.restrictSupport (fullSupport d _)
        (_root_.TR28.retainedWords T) := ht.symm ▸ (e a).property
    exact mem_fullSupport.mp ((mem_restrictSupport_iff _ _ _).mp hm).1
  · intro x hx hw
    have hxone : dickePower d _ x = 1 := (dickePower_zero_or_one x).resolve_left hx
    have hT : x ∈ T := by
      rw [← ht]
      refine (mem_restrictSupport_iff _ _ _).mpr ⟨mem_fullSupport.mpr hxone, fun i => ?_⟩
      obtain ⟨a, ha⟩ := hw i
      exact (mem_retainedWords_iff T i _).mpr ⟨(e a).val, (e a).property, ha⟩
    obtain ⟨a, ha⟩ := e.surjective ⟨x, hT⟩
    exact ⟨a, congrArg Subtype.val ha⟩

/-- Full-support isolation provides an exact counting inequality without any probability conventions. -/
theorem finite_isolation_count [DecidableEq K] {n t : ℕ} {d : Fin n → ℕ} (hk : 2 ≤ modeCount d)
    (B : Finset K) (hL : ((modeCount d - 1 : ℕ) : K) ≠ 0)
    (hf : FieldAverageFree (modeCount d - 1) B) :
    (balancedSet (DickeSupport d) t).card * (B.card * Fintype.card K ^ (Fintype.card (DickeSupport d) * t)) ≤
      Fintype.card K ^ (Fintype.card (DickeSupport d) * t + (modeCount d - 1)) *
        subrank d (Fintype.card (DickeSupport d) * t) +
      ∑ p ∈ potentialPairs d t, (liveSamples B (fieldEdge (by omega : 0 < modeCount d) p.1) ∩
        liveSamples B (fieldEdge (by omega : 0 < modeCount d) p.2)).card := by
  classical
  have hk' : 0 < modeCount d := by omega
  let N := Fintype.card (DickeSupport d) * t
  obtain ⟨s, he, hinj, hs⟩ := _root_.TR28.uniform_isolation_extraction (modeCount d) (fun _ => Word n N)
    (fullSupport d N) (candidateEdges d t) (Sample K d N) (localFilters hk' B) hk' (candidateEdges_subset d t)
  have hmatch := restriction_of_isolated hk' B s he hinj
  have hsub := (subrank_isGreatest d hk N).2 hmatch
  rw [sum_survivors hk' B hL hf, sum_collisions hk' B] at hs
  calc
    _ ≤ Fintype.card (Sample K d N) *
        (_root_.TR28.isolatedCandidates (fullSupport d N) (candidateEdges d t) (localFilters hk' B s)).card +
        ∑ p ∈ potentialPairs d t, (liveSamples B (fieldEdge hk' p.1) ∩
          liveSamples B (fieldEdge hk' p.2)).card := hs
    _ ≤ _ := by
      simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add] using
        Nat.add_le_add_right (Nat.mul_le_mul_left (Fintype.card (Sample K d N)) hsub) _

end NLA.TR28

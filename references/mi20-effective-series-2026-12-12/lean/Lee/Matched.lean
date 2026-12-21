import Lee.GroupBlock
import Lee.NeutralSpec
import Lee.NeutralAppend

/-!
When the two nonzero spectra match after splitting each positive
eigenvalue into m-1 equal parts, the matrix is neutral. This only uses
the multiset of eigenvalues. All leftover zero eigenspaces are allowed.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair
open Matrix Lee.Neutral

private theorem split_sign (s : Multiset ℝ) :
    ∃ k : ℕ, s = s.filter (0 < ·) + (((s.map Neg.neg).filter (0 < ·)).map Neg.neg)
      + Multiset.replicate k 0 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨k, hk⟩ := ih
    rcases lt_trichotomy a 0 with h|rfl|h
    · refine ⟨k, ?_⟩
      rw [Multiset.filter_cons_of_neg _ (not_lt.mpr h.le), Multiset.map_cons,
        Multiset.filter_cons_of_pos _ (neg_pos.mpr h), Multiset.map_cons, neg_neg,
        ← Multiset.singleton_add, ← Multiset.singleton_add]
      conv_lhs => rw [hk]
      ac_rfl
    · refine ⟨k+1, ?_⟩
      rw [Multiset.filter_cons_of_neg _ (lt_irrefl _), Multiset.map_cons, neg_zero,
        Multiset.filter_cons_of_neg _ (lt_irrefl _), Multiset.replicate_succ,
        ← Multiset.singleton_add, ← Multiset.singleton_add]
      conv_lhs => rw [hk]
      ac_rfl
    · refine ⟨k, ?_⟩
      rw [Multiset.filter_cons_of_pos _ h, Multiset.map_cons,
        Multiset.filter_cons_of_neg _ (not_lt.mpr (neg_nonpos.mpr h.le)),
        ← Multiset.singleton_add, ← Multiset.singleton_add]
      conv_lhs => rw [hk]
      ac_rfl

private theorem paired_blocks {m : ℕ} (hm : 2 ≤ m)
    (s : Multiset ℝ) (hs : Positive s) :
    HasNeutral m (s + (expand (m-1) s).map Neg.neg) := by
  induction s using Multiset.induction_on with
  | empty => simpa [expand] using zeros_neutral hm 0
  | cons a s ih =>
    obtain ⟨Q,hq,hn,he⟩ := group_block hm (hs a (Multiset.mem_cons_self _ _))
    have hg : HasNeutral m ({a} + (m-1) • ({-(a/((m-1:ℕ):ℝ))} : Multiset ℝ)) :=
      ⟨Fin m, inferInstance, inferInstance, Q, hq, hn, he⟩
    have hh := hg.add (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    convert hh using 1
    simp only [expand, ← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton,
      smul_add, Multiset.map_nsmul]
    ac_rfl

theorem matched_neutral {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 2 ≤ m)
    {Q : Matrix ι ι ℂ} (hq : Q.IsHermitian) (h : Matched m Q) :
    IsNeutral m Q := by
  have en : spec (-Q) = (spec Q).map Neg.neg := by
    simp [spec, Lee.Block.roots_charpoly_neg, Multiset.map_map]
  obtain ⟨k,hk⟩ := split_sign (spec Q)
  rw [← en] at hk
  change spec Q = pos Q + (neg Q).map Neg.neg + Multiset.replicate k 0 at hk
  have hp : Positive (pos Q) := fun _ hx => (Multiset.mem_filter.mp hx).2
  have hw := (paired_blocks hm (pos Q) hp).add (zeros_neutral hm k)
  rw [show expand (m-1) (pos Q) = neg Q from h, ← hk] at hw
  obtain ⟨κ, _, _, R, hr, hn, he⟩ := hw
  exact neutral_of_spec hq hr he.symm hn

end Lee.Pair

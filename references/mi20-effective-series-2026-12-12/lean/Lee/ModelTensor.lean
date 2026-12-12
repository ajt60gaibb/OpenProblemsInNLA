import Lee.ModelAdd
import Lee.ModelAtom
import Lee.ModelScale

/-!
Amplifying a positive matrix pair by the diagonal matrix of an arbitrary
finite multiset of positive real numbers. Direct sums keep track of the
matrix order and both objective traces.
-/

set_option autoImplicit false
noncomputable section
namespace Lee.Pair

variable {p u v : ℝ} {n : ℕ} {P N R : Multiset ℝ}

private theorem split_positive {x : ℝ} (h : Positive (x ::ₘ R)) : 0 < x ∧ Positive R :=
  ⟨h x (Multiset.mem_cons_self _ _), fun y hy => h y (Multiset.mem_cons_of_mem hy)⟩

theorem Model.tensor (h : Model p n P N u v) (hp : 0 < p) (hr : Positive R) :
    Model p (R.card*n) (prod R P) (prod R N) (mass p R * u) (mass p R * v) := by
  induction R using Multiset.induction_on with
  | empty => simpa [prod, mass] using atom_zero p
  | @cons x S ih =>
    obtain ⟨hx,hs⟩ := split_positive hr
    simpa [prod, mass, add_mul, add_comm] using (h.scale hp hx).add (ih hs)

theorem Model.copies (h : Model p n P N u v) (b : ℕ) :
    Model p (b*n) (b • P) (b • N) ((b:ℝ)*u) ((b:ℝ)*v) := by
  induction b with
  | zero => simpa using atom_zero p
  | succ b ih =>
    simpa [add_mul, add_smul] using ih.add h

theorem model_pos (hp : 0 < p) (h : Positive P) : Model p P.card P 0 0 0 := by
  induction P using Multiset.induction_on with
  | empty => simpa using atom_zero p
  | @cons x S ih =>
    obtain ⟨hx,hs⟩ := split_positive h
    simpa [Nat.add_comm, Multiset.singleton_add] using (atom_pos hp hx).add (ih hs)

theorem model_neg (hp : 0 < p) (h : Positive N) : Model p N.card 0 N 0 (mass p N) := by
  induction N using Multiset.induction_on with
  | empty => simpa [mass] using atom_zero p
  | @cons x S ih =>
    obtain ⟨hx,hs⟩ := split_positive h
    simpa [mass, Nat.add_comm, Multiset.singleton_add] using (atom_neg hp hx).add (ih hs)

end Lee.Pair

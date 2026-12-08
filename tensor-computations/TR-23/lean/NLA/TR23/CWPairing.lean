import NLA.TR23.Interpolation
import TR23.Exchange
import TR23.CWDefinitions
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace NLA.TR23

open scoped BigOperators
open _root_.TR23.Exchange
open _root_.TR23 (cw8 CWCoord)

abbrev PairAux := Unit ⊕ (Fin 4 × Bool)
abbrev Aux := Unit ⊕ InnerCoord

def pairRepresentative (p : Fin 4) : Group64 :=
  ![(0,1), ((p.val % 2 : ℕ),1), ((p.val / 2 : ℕ),1)]

def groupMember (p : Fin 4 × Bool) : Group64 :=
  if p.2 then pairRepresentative p.1 + shift else pairRepresentative p.1

private theorem groupMember_mem : ∀ p, groupMember p ∈ innerSet := by decide

def innerMember (p : Fin 4 × Bool) : InnerCoord := ⟨groupMember p, groupMember_mem p⟩

private theorem innerMember_bij : Function.Bijective innerMember := by
  constructor
  · change ∀ a b, innerMember a = innerMember b → a = b
    decide
  · change ∀ b, ∃ a, innerMember a = b
    decide

noncomputable def auxEquiv : PairAux ≃ Aux :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective _ innerMember_bij)

def auxPaired {R : Type*} [CommRing R] : Aux → Aux → Aux → R
  | .inl _, .inr r, .inr s => if r.val + s.val = shift then 1 else 0
  | .inr r, .inl _, .inr s => if r.val + s.val = shift then 1 else 0
  | .inr r, .inr s, .inl _ => if r.val + s.val = shift then 1 else 0
  | _, _, _ => 0

def pairedCode {R : Type*} [CommRing R] : PairAux → PairAux → PairAux → R
  | .inl _, .inr r, .inr s => if r.1 = s.1 ∧ r.2 ≠ s.2 then 1 else 0
  | .inr r, .inl _, .inr s => if r.1 = s.1 ∧ r.2 ≠ s.2 then 1 else 0
  | .inr r, .inr s, .inl _ => if r.1 = s.1 ∧ r.2 ≠ s.2 then 1 else 0
  | _, _, _ => 0

private theorem pair_iff :
    ∀ a b, (innerMember a).val + (innerMember b).val = shift ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  decide

theorem auxPaired_map {R : Type*} [CommRing R] (x y z : PairAux) :
    auxPaired (R := R) (auxEquiv x) (auxEquiv y) (auxEquiv z) = pairedCode x y z := by
  cases x <;> cases y <;> cases z <;> simp [auxEquiv, auxPaired, pairedCode, pair_iff]

def pairMatrix : PairAux → CWCoord → GaussianInt
  | .inl _, i => if i = 0 then 1 else 0
  | .inr p, i =>
    if i.val = 2 * p.1.val + 1 then 1 else
    if i.val = 2 * p.1.val + 2 then
      if p.2 then ⟨0,-1⟩ else ⟨0,1⟩
    else 0

def cwPairContraction (x y z : PairAux) : GaussianInt :=
  ∑ i : CWCoord, ∑ j : CWCoord, ∑ k : CWCoord,
    (cw8 i j k : GaussianInt) * pairMatrix x i * pairMatrix y j * pairMatrix z k

private theorem diagonalZeroContract (a b c : CWCoord → GaussianInt) :
    (∑ i : CWCoord, ∑ j : CWCoord, ∑ k : CWCoord,
      (if i = 0 ∧ j = k ∧ j ≠ 0 then 1 else 0) * a i * b j * c k) =
      ∑ j : CWCoord, if j = 0 then 0 else a 0 * b j * c j := by
  have hk (i j : CWCoord) :
      (∑ k : CWCoord, (if i = 0 ∧ j = k ∧ j ≠ 0 then 1 else 0) * a i * b j * c k) =
        if i = 0 then if j = 0 then 0 else a i * b j * c j else 0 := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi,hj]
      · simp only [hi,hj,true_and,if_true,if_false,ite_mul,one_mul,zero_mul]
        simp [hj]
    · simp [hi]
  simp_rw [hk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

private theorem cwPairContraction_sparse (x y z : PairAux) :
    cwPairContraction x y z =
      (∑ j : CWCoord, if j = 0 then 0 else pairMatrix x 0 * pairMatrix y j * pairMatrix z j) +
      (∑ j : CWCoord, if j = 0 then 0 else pairMatrix y 0 * pairMatrix x j * pairMatrix z j) +
      ∑ j : CWCoord, if j = 0 then 0 else pairMatrix z 0 * pairMatrix x j * pairMatrix y j := by
  simp only [cwPairContraction, cw8, Int.cast_add, add_mul, Finset.sum_add_distrib,
    apply_ite (fun x : ℤ => (x : GaussianInt)), Int.cast_one, Int.cast_zero]
  rw [diagonalZeroContract]
  congr 1
  · congr 1
    rw [Finset.sum_comm, ← diagonalZeroContract]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : i = 0 ∧ j = k ∧ j ≠ 0
    · simp [h,mul_comm,mul_assoc]
    · simp [h]
  · rw [← diagonalZeroContract]
    have hsort :
        (∑ i : CWCoord, ∑ j : CWCoord, ∑ k : CWCoord,
          (if k = 0 ∧ i = j ∧ i ≠ 0 then (1 : GaussianInt) else 0) *
          pairMatrix x i * pairMatrix y j * pairMatrix z k) =
        ∑ k : CWCoord, ∑ i : CWCoord, ∑ j : CWCoord,
          (if k = 0 ∧ i = j ∧ i ≠ 0 then (1 : GaussianInt) else 0) *
          pairMatrix x i * pairMatrix y j * pairMatrix z k := by
      calc
        _ = ∑ i : CWCoord, ∑ k : CWCoord, ∑ j : CWCoord, _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    rw [hsort]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem cw_pair_contraction_int (x y z : PairAux) :
    cwPairContraction x y z = 2 * pairedCode x y z := by
  rw [cwPairContraction_sparse]
  revert x y z
  decide

open ThreeRank (Tensor3 contract)
noncomputable section

def cwRankTensor : Tensor3 CWCoord := fun i j k => (_root_.TR23.cw8 i j k : ℂ)

def cwAuxMatrix (x : Aux) (i : CWCoord) : ℂ :=
  GaussianInt.toComplex (pairMatrix (auxEquiv.symm x) i)

theorem cw_paired_contract :
    contract cwAuxMatrix cwRankTensor = ThreeRank.scale 2 (auxPaired (R := ℂ)) := by
  funext x y z
  obtain ⟨a, rfl⟩ := auxEquiv.surjective x
  obtain ⟨b, rfl⟩ := auxEquiv.surjective y
  obtain ⟨c, rfl⟩ := auxEquiv.surjective z
  have h := congrArg GaussianInt.toComplex (cw_pair_contraction_int a b c)
  have hcode : GaussianInt.toComplex (pairedCode a b c) = (pairedCode a b c : ℂ) := by
    cases a <;> cases b <;> cases c <;> simp [pairedCode, apply_ite GaussianInt.toComplex]
  simp only [ThreeRank.scale, auxPaired_map]
  have htwo : GaussianInt.toComplex (2 : GaussianInt) = (2 : ℂ) := by
    rw [show (2 : GaussianInt) = 1 + 1 from (by decide), map_add, map_one]
    norm_num
  simpa [contract, cwAuxMatrix, cwRankTensor, cwPairContraction, hcode, htwo] using h

end

end NLA.TR23

import Lee.BackConvert
import Lee.BackStationary
import Lee.BackSingular

/-! Restore the prescribed difference after minimizing along a unitary orbit. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Back
open Lee.Block Matrix NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem deconjugate {X Y Q : Matrix ι ι ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (U : Matrix.unitaryGroup ι ℂ)
    (hd : X-Y = (U : Matrix ι ι ℂ) * Q * (U : Matrix ι ι ℂ)ᴴ) (p : ℝ) :
    ∃ X' Y' : Matrix ι ι ℂ, X'.PosSemidef ∧ Y'.PosSemidef ∧ X'-Y' = Q ∧
      fidelityPower p X' Y' = fidelityPower p X Y ∧
      spectralSum (fun z => z ^ p) Y' = spectralSum (fun z => z ^ p) Y := by
  let V := (U : Matrix ι ι ℂ)
  have he : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
  have he' : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  have hc (A : Matrix ι ι ℂ) : (Vᴴ * A * V).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, he, Matrix.one_mul]
  have hy' := hy.conjTranspose_mul_mul_same V
  refine ⟨_,_,hx.conjTranspose_mul_mul_same V,hy',?_,?_,?_⟩
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]
    change Vᴴ * (V * Q * Vᴴ) * V = Q
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he', Matrix.one_mul, Matrix.mul_assoc,
      he', Matrix.mul_one]
  · have hxy : (Vᴴ * X * V) * (Vᴴ * Y * V) = Vᴴ * (X*Y) * V := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ V Vᴴ, he,
        Matrix.mul_one, Matrix.mul_assoc Vᴴ X]
    unfold fidelityPower spectralSum
    rw [sandwich_charpoly _ hy', sandwich_charpoly _ hy,hxy,hc]
  · unfold spectralSum
    rw [hc]

end Lee.Back

namespace Lee.Cert
open Lee.Block Lee.Back Matrix NLA.MI20
open scoped Matrix ComplexOrder MatrixOrder

/-- Reverse block transfer in the full subquadratic range. -/
theorem fromBlock {p : ℝ} (hp : 1 < p) (hp' : p < 2) : FromBlock p := by
  apply fromBlock_of_posDef hp hp'
  intro n Q Z hq hz
  obtain ⟨U,hu,hc⟩ := back_stationary (Z:=Z) hp hp' hq
  have hr := Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix (Fin n) (Fin n) ℂ) hq
  obtain ⟨X,Y,hx,hy,hd,hf,ht⟩ := stationary_pair hp hp' hr hz hc
  obtain ⟨X',Y',hx',hy',hd',hf',ht'⟩ := deconjugate hx hy U hd p
  exact ⟨X',Y',hx',hy',hd',hf'.trans hf,(ht'.trans ht).le.trans hu⟩

end Lee.Cert

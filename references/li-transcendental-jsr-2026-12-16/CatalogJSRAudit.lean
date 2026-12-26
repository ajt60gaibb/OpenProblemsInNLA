import Referee

/-! Statement checks for the two joint spectral radius catalog entries.
The limit uses all words with repetition, in application order, and
the operator norm of the complex Euclidean linear map. -/

open Filter Polynomial
open scoped Topology Matrix.Norms.L2Operator ENNReal NNReal

namespace NLA.CatalogJSR

set_option maxHeartbeats 1500000

def IsEuclideanRate {d : ℕ} (S : Finset (JSR.Mat d ℚ)) (hS : S.Nonempty) (r : ℝ) : Prop :=
  letI : Nonempty S := hS.to_subtype
  Tendsto (fun n : ℕ => Finset.univ.sup' Finset.univ_nonempty (fun w : Fin n → S =>
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
      ((List.ofFn w).foldl (fun M A => A.val.map (algebraMap ℚ ℂ) * M) 1)‖ ^
        (1 / (n : ℝ)))) atTop (𝓝 r)

/-- Mathlib's complex spectrum of the rational matrix is its finite
eigenvalue spectrum. Its radius is attained and bounds all eigenvalue moduli. -/
theorem rational_radius_is_eigenvalue_max {d : ℕ} (hd : 0 < d) (A : JSR.Mat d ℚ) :
    ∃ z : ℂ, z ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ∧ ‖z‖ = JSR.rationalRadius A ∧
      ∀ w ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)), ‖w‖ ≤ ‖z‖ := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨z, hz, hR⟩ :=
    spectrum.exists_nnnorm_eq_spectralRadius (A.map (algebraMap ℚ ℂ))
  refine ⟨z, hz, ?_, fun w hw => ?_⟩
  · rw [JSR.rationalRadius, ← hR, ENNReal.coe_toReal, coe_nnnorm]
  · have h : (‖w‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map (algebraMap ℚ ℂ)) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (k : ℂ) _ => (‖k‖₊ : ℝ≥0∞)) w hw
    rw [← hR] at h
    exact_mod_cast h

theorem mf04 :
    ∃ d : ℕ, 0 < d ∧ ∃ (S : Finset (JSR.Mat d ℚ)) (hS : S.Nonempty) (r : ℝ),
      (∀ A ∈ S, ∀ i j, 0 ≤ A i j) ∧ IsEuclideanRate S hS r ∧
        ¬ ∃ w : List S, 0 < w.length ∧
          JSR.rationalRadius ((w.map Subtype.val).reverse.prod) ^ (1 / (w.length : ℝ)) = r := by
  obtain ⟨d, hd, S, hS, hnonneg, hword⟩ := JSR.Paper.op00161
  refine ⟨d, hd, S, hS, JSR.rationalJSR S hS, hnonneg, ?_, hword⟩
  exact Referee.complex_limit S hS

theorem mf10 :
    ¬ ∀ d : ℕ, 0 < d → ∀ (S : Finset (JSR.Mat d ℚ)) (hS : S.Nonempty)
      (r : ℝ), IsEuclideanRate S hS r → ∃ p : ℤ[X], p ≠ 0 ∧ aeval r p = 0 := by
  intro h
  apply JSR.Paper.negative
  intro d hd S hS
  exact h d hd S hS _ (Referee.complex_limit S hS)

#print axioms JSR.Paper.op00161
#print axioms JSR.Paper.negative
#print axioms rational_radius_is_eigenvalue_max
#print axioms mf04
#print axioms mf10

end NLA.CatalogJSR

import Lee.RateCore
import Lee.WaResult
import Lee.WtProof

/-! Unrestricted logarithmic error bound for the optimal Lee constants. -/
set_option autoImplicit false
noncomputable section
namespace Lee

variable {m : ℕ} {p : ℝ}

/-- The polynomial on the bidisk has the specified degree and relative error. -/
theorem Phase.bidisk : Phase.BidiskEstimate :=
  Phase.bidisk_of_weighted Phase.Wt.weighted

/-- One smaller matrix pair works for every real direction. -/
theorem Cert.simultaneous : Cert.PencilTheorem :=
  Cert.pencil_of_bidisk Phase.bidisk

/-- Approximation of the three trace observables at a common order. -/
theorem Cert.threeTraces (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    Cert.ThreeTraces m p :=
  Cert.threeTraces_of_pencil hm hp hp' Cert.simultaneous

/-- A trace inequality for all pairs up to an explicit size extends to every order. -/
theorem Cert.traceExtension (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    Cert.TraceExtension m p :=
  Cert.extension_of_local hm hp hp' (Fore.toBlock hp) (Cert.fromBlock hp hp')
    (Cert.bands hm hp hp') (Cert.threeTraces hm hp hp')

/-- Dimension bound for every order N ≥ 2 and the full subquadratic range. -/
theorem logarithmic (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ sharp m p ^ p - fixed m N p ^ p ∧
    sharp m p ^ p - fixed m N p ^ p ≤ 10^12 * (m:ℝ)^2 / Real.log (N:ℝ) := by
  have hm' : 1 ≤ m := by omega
  have hlo := one_le_fixed hm' (show 1 ≤ N by omega) hp.le hp'.le
  have hhi := Direct.fixed_le_sharp hm' hp hp' N
  exact ⟨sub_nonneg.mpr (Real.rpow_le_rpow (zero_le_one.trans hlo) hhi (by linarith)),
    Cert.order_rate hm hp hp' (Cert.traceExtension hm hp hp') N hN⟩

/-- The order and grid at precision j depend on m,j alone. -/
def approximant (m : ℕ) (p : ℝ) (j : ℕ) : ℝ := Direct.term m (Direct.order m j) p j

def effectiveAnswer (m : ℕ) (p : ℝ) : ℝ :=
  approximant m p 0 + ∑' j, (approximant m p (j+1) - approximant m p j)

/-- An absolute series with a uniform error bound for every truncation. -/
theorem effective_series (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    (∀ j, 0 ≤ sharp m p - approximant m p j ∧
      sharp m p - approximant m p j ≤ 3 * gridTol j) ∧
    HasSum (fun j => approximant m p (j+1) - approximant m p j)
      (sharp m p - approximant m p 0) ∧
    Summable (fun j => |approximant m p (j+1) - approximant m p j|) :=
  Cert.effective_series hm hp hp' (Cert.traceExtension hm hp hp')

theorem effectiveAnswer_eq_sharp (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    effectiveAnswer m p = sharp m p := by
  rw [effectiveAnswer, (effective_series hm hp hp').2.1.tsum_eq, add_sub_cancel]

end Lee

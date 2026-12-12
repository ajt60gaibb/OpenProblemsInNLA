import Lee.BandLocal
import Lee.BandAssembly

/-! Spectral localization for the three traces on arbitrary finite matrices. -/

set_option autoImplicit false
namespace Lee.Cert

/-- Decompose every finite block input into a finite family of bounded inputs
with simultaneous trace error and total order budget at the prescribed scales. -/
theorem bands {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2) :
    Bands m p :=
  bands_of_pos hm hp hp' (positive_band hp hp')

end Lee.Cert

import Lee.FinalRate
import Lee.BackOrbit
import Lee.ForeOrbit
import Lee.BandProof
import Lee.HV
import Lee.PhasePencil
import Lee.BiSigns
import Lee.TailResult
import Lee.TailBridge

/-!
The degree estimate on a bidisk gives an order bound for an entire
Hermitian pencil. The count estimates apply to the undoubled order.
-/
set_option autoImplicit false
noncomputable section
namespace Lee.Cert
open Lee.Phase

theorem pencil_of_bidisk (h : BidiskEstimate) : PencilTheorem :=
  pencil (torus_of_bidisk h) hermitianRepresentation

theorem threeTraces_of_pencil {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : PencilTheorem) : ThreeTraces m p :=
  threeTraces_of_approx hm hp hp' (approx_of_pencil h)

theorem extension_of_pencil {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 < p) (hp' : p < 2)
    (h : PencilTheorem) : TraceExtension m p :=
  extension_of_local hm hp hp' (Lee.Fore.toBlock hp) (fromBlock hp hp') (bands hm hp hp')
    (threeTraces_of_pencil hm hp hp' h)

end Lee.Cert

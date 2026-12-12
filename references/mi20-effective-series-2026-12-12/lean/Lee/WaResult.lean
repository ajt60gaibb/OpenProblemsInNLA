import Lee.WaEnergy
import Lee.WaRelative
import Lee.WpWeight
import Lee.BiSymm

/-! A weighted estimate on the two spheres gives a relative approximation
of a specified branch on the distinguished boundary of the bidisk. -/
set_option autoImplicit false
noncomputable section
namespace Lee.Phase
open Lee.Phase.Wt

theorem bidisk_of_weighted (est : WeightedEstimate) : BidiskEstimate := by
  intro H hH N hN C hc ho hne
  obtain ⟨f,hf,hf0,he⟩ := bi_root hN C ho hne
  have hnz : ∀ z ∈ ClosedBi H, f z ≠ 0 := by
    intro z hz h0
    have hz' := he z hz
    rw [h0, zero_pow hN.ne'] at hz'
    exact pow_ne_zero _ (hne _ _ hz.1 hz.2) hz'.symm
  obtain ⟨η,hη,hl,hr⟩ := weight_bounds hH hN C hne he
  obtain ⟨hψ,heq,hcur⟩ := weight_valid hH hN C hη
  obtain ⟨u,G,hu,hu',herr⟩ := small_error est hH spherePair_mem spherePair_inv hψ heq hcur hl hf
  have hp := relative hH hf hnz (fun z hz => (hψ z hz).continuousAt.continuousWithinAt)
    hr hu hu' G herr
  obtain ⟨K,hK,hg⟩ := bi_symm hN C hc f hf.continuousOn hf0 he G hp hne
  exact ⟨f,K,hf.continuousOn,hf0,he,hK,hg⟩

end Lee.Phase

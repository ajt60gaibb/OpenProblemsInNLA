import Lee

/-! The full MI-20 theorem, the finite sums and all four analytic inputs. -/
#print NLA.MI20.matrixAbs
#print NLA.MI20.schattenNorm
#print Lee.fixed
#print Lee.sharp
#print Lee.Direct.order
#print Lee.approximant
#print Lee.effectiveAnswer
#check Lee.solution
#check Lee.truncation
#check Lee.effective_series
#check Lee.logarithmic
#check Lee.effectiveAnswer_eq_sharp
#check Lee.effectiveAnswer_eq

/-! The series using consecutive orders. -/

#print Lee.answer
#print Lee.U
#print Lee.Direct.term
#print Lee.Direct.mesh
#print Lee.Direct.power
#print Lee.Direct.codeCount
#print Lee.gridTol
#print Lee.grid
#print Lee.fracValue
#print Lee.gridMoment
#print Lee.ratio
#check Lee.exact_series
#check Lee.optimal
#check Lee.refutation
#check Lee.series_isLeast_all
#check Lee.approx_uniform
#check Lee.fixed_uniform
#check Lee.normalized_fixed
#check Lee.Direct.fixed_error
#check Lee.Direct.split_error
#check Lee.Direct.uniform_along

/-! Finite-order transfer and the two unconditional ranges of the rate. -/
#print Lee.Pair.ratios
#check Lee.Pair.reduction
#check Lee.Neutral.major
#check Lee.Pair.from_tuple
#check Lee.Pair.finite_transfer
#print Lee.Taper.size
#check Lee.Taper.transfer
#check Lee.sharp_two
#check Lee.fixed_two
#print Lee.Cost.AtOrder
#check Lee.Cost.moderate
#check Lee.Cost.near_boundary
#check Lee.Cost.cost_log
#check Lee.Cert.small_tests
#check Lee.Cert.scale_control

/-! The hypotheses of the intermediate implications are proved below. -/
#print Lee.Cert.Tests
#print Lee.Cert.TraceExtension
#print Lee.Cert.ToBlock
#print Lee.Cert.FromBlock
#print Lee.Cert.Bands
#print Lee.Cert.ThreeTraces
#check Lee.Cert.extension_of_local
#check Lee.Cert.order_rate
#check Lee.Cert.logarithmic
#check Lee.Cert.effective_series

/-! The four local lemmas and the unconditional extension estimate. -/
#check Lee.Fore.toBlock
#check Lee.Cert.fromBlock
#check Lee.Cert.bands
#check Lee.Cert.threeTraces
#check Lee.Cert.traceExtension
#print Lee.Cert.PencilTheorem
#check Lee.Cert.simultaneous
#print Lee.Cert.HermitianRepresentation
#check Lee.Cert.hermitianRepresentation
#print Lee.Phase.BidiskEstimate
#check Lee.Phase.bidisk
#print Lee.Phase.Wt.WeightedEstimate
#check Lee.Phase.Wt.weighted

/-! Alternate formulations and intermediate implications. -/
#print Lee.Direct.OrderRate
#check Lee.Direct.effective_of_order
#print Lee.Paper.GridUpper
#print Lee.Paper.GridLower
#check Lee.Paper.effective_of_grid
#print Lee.Block.DeterminantalRepresentation
#check Lee.Block.forward_of_representation

/-! Kernel dependencies, including the conditional implications. -/
#print axioms Lee.exact_series
#print axioms Lee.optimal
#print axioms Lee.refutation
#print axioms Lee.mi20
#print axioms Lee.series_isLeast_all
#print axioms Lee.absolute_convergence
#print axioms Lee.approx_uniform
#print axioms Lee.fixed_uniform
#print axioms Lee.fixed_isLeast_all
#print axioms Lee.normalized_fixed
#print axioms Lee.normalized_witnesses
#print axioms Lee.fixed_attained
#print axioms Lee.abs_diff_hs_sq
#print axioms Lee.schatten_triangle
#print axioms Lee.round_hs
#print axioms Lee.Direct.fixed_error
#print axioms Lee.Direct.fixed_formula
#print axioms Lee.Direct.split_error
#print axioms Lee.Direct.uniform_along
#print axioms Lee.Direct.series
#print axioms Lee.Direct.effective_of_order
#print axioms Lee.Paper.tests_card
#print axioms Lee.Paper.effective_of_grid
#print axioms Lee.Block.det_linearize
#print axioms Lee.Block.hyperbolic_pair
#print axioms Lee.Block.forward_of_representation
#print axioms Lee.Neutral.span_bound
#print axioms Lee.Neutral.powers
#print axioms Lee.Neutral.major
#print axioms Lee.Neutral.reverse
#print axioms Lee.Pair.from_tuple
#print axioms Lee.Pair.matched_neutral
#print axioms Lee.Pair.balance
#print axioms Lee.Pair.finite_transfer
#print axioms Lee.Pair.pair_isLUB
#print axioms Lee.Pair.reduction
#print axioms Lee.Taper.tangent
#print axioms Lee.Taper.supermod
#print axioms Lee.Taper.weighted_sums
#print axioms Lee.Taper.gain_lower
#print axioms Lee.Taper.assemble
#print axioms Lee.Taper.transfer
#print axioms Lee.sharp_two
#print axioms Lee.fixed_two
#print axioms Lee.Cost.moderate
#print axioms Lee.Cost.near_boundary
#print axioms Lee.Cost.block_log
#print axioms Lee.Cost.cost_log
#print axioms Lee.Cost.depth_loss
#print axioms Lee.Cost.transfer_size
#print axioms Lee.Cost.of_cost
#print axioms Lee.Cert.dual
#print axioms Lee.Cert.small_tests
#print axioms Lee.Cert.scale_control
#print axioms Lee.Cert.score_bound
#print axioms Lee.Cert.extension_of_local
#print axioms Lee.Cert.order_rate
#print axioms Lee.Cert.logarithmic
#print axioms Lee.Cert.effective_series
#print axioms Lee.Fore.toBlock
#print axioms Lee.Cert.fromBlock
#print axioms Lee.Cert.bands
#print axioms Lee.Cert.threeTraces
#print axioms Lee.Cert.traceExtension
#print axioms Lee.Cert.alt
#print axioms Lee.Cert.positive_band
#print axioms Lee.Cert.band_schur
#print axioms Lee.Cert.band_masks
#print axioms Lee.Phase.Wt.bochner
#print axioms Lee.Phase.Wt.weighted
#print axioms Lee.Phase.Wt.weight_valid
#print axioms Lee.Phase.Wt.cutoff
#print axioms Lee.Phase.Wt.spherePair_inv
#print axioms Lee.Phase.Wt.spherePair_mem
#print axioms Lee.Phase.Wt.torus_bound
#print axioms Lee.Phase.Wt.numerical
#print axioms Lee.Phase.Wt.small_error
#print axioms Lee.Phase.Wt.relative
#print axioms Lee.Phase.bi_root
#print axioms Lee.Phase.bi_symm
#print axioms Lee.Phase.bidisk
#print axioms Lee.Phase.torus_of_bidisk
#print axioms Lee.Phase.phaseCount
#print axioms Lee.Phase.phaseTail
#print axioms Lee.HV.polynomial_realization
#print axioms Lee.Cert.hermitianRepresentation
#print axioms Lee.Phase.pencil
#print axioms Lee.Cert.simultaneous
#print axioms Lee.Cert.clip
#print axioms Lee.Cert.posTrace_le_of_tail
#print axioms Lee.Cert.tail_schur
#print axioms Lee.Cert.close_of_pencils
#print axioms Lee.Cert.approx_of_pencil
#print axioms Lee.Cert.threeTraces_of_approx
#print axioms Lee.logarithmic
#print axioms Lee.effective_series
#print axioms Lee.effectiveAnswer_eq_sharp
#print axioms Lee.effectiveAnswer_eq
#print axioms Lee.solution
#print axioms Lee.truncation

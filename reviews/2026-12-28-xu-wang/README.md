# Review of the Xu–Wang second edition and the MF-01 bounds

This 28 December 2026 catalog review by OpenAI Codex compares the original
problem statements to the manuscripts and pinned Lean definitions.

## MF-01

The [catalog target](../../matrix-functions-and-stability/MF-01/README.md)
requires matching asymptotic bounds for the unrestricted infimum with
explicit dependence on both the budget and the gap. Theorem 1 and §§2.1–2.2
of [Xu's preprint](https://doi.org/10.5281/zenodo.25578438) and Chapter
10, p. 230 of the [monograph](https://doi.org/10.5281/zenodo.25709230)
give several statements. The finite radical formula and the uniform
comparison resolve this target.

- In `SignBudget.Model`, `Built` begins with the real span of $`1,x`$
  and adjoins the product of two available polynomials per gate. Zero
  products pad a shorter program. A scalar product is already in the
  span, so allowing a redundant gate does not change feasibility.
  `Compiler.readout_feasible` and `Compiler.readout_complete`
  give both directions between this model and the universal circuit.
- `MF01.band` is exactly the union of the two closed intervals.
  `MF01.worst_is_max` establishes the maximum for one fixed
  polynomial. `MF01.optimal_eq` identifies the infimum of these maxima
  with the infimum of feasible error bounds in the development.
  This requires no optimal program to attain the infimum.
- For a budget $`m`$, set $`n=p=2^m`$. The moment uses $`N=4pn+1`$
  cosine samples on the positive interval and their negatives. Averaging
  the resulting Laurent polynomial exactly extracts the constant
  coefficient. Thus `rationalScore` is a finite polynomial over
  the rationals in the gap and circuit weights before specialization.
  The relevant residual raised to the $`p`$-th power has frequencies in
  $`[-pn,pn]`$. Orthogonality and Cauchy–Schwarz bound the sup error to
  the power $`2p`$ by the moment, and bounding both residuals on the
  grid gives the reverse comparison with factor $`2N`$.
- The formula first substitutes the actual gap into `rationalScore`.
  The stationary-algebra pencil `Pencil.pencil` uses bounded
  normal forms of the polynomial objective. Its characteristic
  polynomial gives the coefficient list in `Pencil.crest`.
  `RationalTest.full` constructs a finite list of pairs giving
  a power and a positive coefficient ratio. `comparePower`
  accepts pairs by Sturm sign computations on finite polynomials,
  and `choosePacket` orders accepted pairs by integer powers and
  exact coefficient comparisons. The selected pair $`(k,w)`$ gives
  $`U_m(\delta)=w^{1/(2pk)}`$.
- The minimization over real circuit weights occurs in the proof of the
  comparison. The displayed bound itself executes a finite sequence
  of exact arithmetic operations and comparisons at the input gap,
  followed by one radical. The moment infimum is estimated within a
  factor of two, giving a combined factor $`(4N)^{1/(2p)}`$ in the
  error. At $`p=2^m`$ it is bounded by $`2^{(2m+5)/2^{m+1}}`$, which tends
  to one independently of the gap. This meets the explicit-dependence
  requirement even though the finite computation can be very large.

The checked target declarations are `SignBudget.MF01.oneRoot_bounds`,
`SignBudget.MF01.oneRoot_asymptotic`, and
`SignBudget.MF01.oneRoot_strict`. The last follows from an actual
rational program with a strict error bound. The separate question
of convergence of the growth rate at a fixed gap remains open.
[Model and formal definitions](https://github.com/nuodeng33/open-math-lean-studies/tree/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget/Lean/SignBudget)

The Zenodo source archive has MD5 `517ce4d755f84a3bb4d112a45654e7ac`.
The 106 Lean and Lake inputs matched the corresponding Git blobs at the
[pinned revision](https://github.com/nuodeng33/open-math-lean-studies/tree/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget).
In the extracted `SignBudget/Lean` directory, run `lake exe cache get`
and `python3 check.py` with Lean 4.37.1. The
[macOS arm64 replay](mf01-lean-replay.log) records the build, dependency
commits, axiom queries and kernel replay of the project import closure.

## MF-25

In §6.5 the text separates the three remaining gap decisions from the
coverage and exclusion hypotheses. At the [second-edition revision](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2),
`MF25.LocalConvexity.Circuits.actual_inputs` discharges the latter
and `density_windows` gives all three dichotomies unconditionally.
The underlying `Targets` subtype requires a nonzero leading
coefficient, `E` uses actual real programs, and `no_gap_iff`
identifies absence of a gap with real coverage by closure in the exact
degree. The printed replay log reports success, with the axiom report
listing only the standard three axioms for `density_windows`.
[Model and closure bridge](https://github.com/nuodeng33/open-math-lean-studies/blob/842df5cff43432a86a1e0f46f400ace4af3f8989/Monograph/Legacy4371/Connections/LocalConvexityBridge.lean)

Theorem 3.9 and `ordered_B_degree_even` concern the generic complex
degree of the original ordered B map, including all 33 parameters.
The real parity conclusion has the `Ordinary` hypothesis. An even
number of real preimages can be zero, and the result concerns one
chart, so the exact real density question for the union of all
six-product program images remains open. The catalog review read
the authors' pinned theorem declarations and replay receipts for
these MF-25 results.
[Parity receipts](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2/OrderedConclusionReceipts)

# TR-21 in Lean

[Solution.lean](Solution.lean) exports the original comparison and its
coefficient-one version in the namespace `NLA.Statements.TR21`.
[NUMERICAL_TARGETS.md](NUMERICAL_TARGETS.md) describes the exact target and
links to the previously reviewed statement.

The proof follows Sections 3–5 of Arav Bhattacharyya’s
[A Seginer comparison for random tensors](https://doi.org/10.5281/zenodo.25844338)
(v1, 31 December 2026). All indices stay in the original rectangle.
The counterexamples in Section 2.1 and the hypergraph application in Section 6
are outside the formalisation of TR-21.

The original conjecture is due to
[Lucca and Pesenti](https://arxiv.org/abs/2607.07308). The preserved
[Haidary submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/c46cd800252cfdfdbaf2bc28327fdc4d09afdc94/references/haidary-resolutions-2026-09-30/TR-21-Seginer-comparison-revised.tex)
gives a separate proof. The truncation argument in the direct proof follows
[Lin and Lu](https://arxiv.org/abs/2610.39389).

## Proof map

| Section | Main step | Lean source |
| --- | --- | --- |
| 3 | Test along a fibre and take expectations | [Fiber.lean](NLA/TR21/Fiber.lean) |
| 4.1 | Conditional Jensen over the independent copy | [Symmetrization.lean](NLA/TR21/Symmetrization.lean) |
| 4.1–4.2 | Truncate at twice the expected largest absolute entry | [Truncation.lean](NLA/TR21/Truncation.lean), [Reduction.lean](NLA/TR21/Reduction.lean) |
| 4.3 | Compare fibre maxima and control the second moment along a longest fibre | [Expectation.lean](NLA/TR21/Expectation.lean), [Variance.lean](NLA/TR21/Variance.lean) |
| 5.1 | Extend from the dyadic net one mode at a time | [DyadicNet.lean](NLA/TR21/DyadicNet.lean) |
| 5.2–5.3 | Bound large summands along fibres and group the clipped sums | [Heavy.lean](NLA/TR21/Heavy.lean), [DyadicGroups.lean](NLA/TR21/DyadicGroups.lean) |
| 5.4 | Bound the exponential moment by symmetry and the cosh series | [GroupTail.lean](NLA/TR21/GroupTail.lean) |
| 5.5 | Count visible patterns, sum the four terms and prove Theorem 2 | [Patterns.lean](NLA/TR21/Patterns.lean), [Weights.lean](NLA/TR21/Weights.lean), [Simultaneous.lean](NLA/TR21/Simultaneous.lean) |
| 5.6 | Choose the random scale, apply the net bound and restore the cutoff | [BoundedTail.lean](NLA/TR21/BoundedTail.lean) |
| 5.6 | Integrate on the good event and its complement | [Expectation.lean](NLA/TR21/Expectation.lean) |
| 4.3 | Assemble the full comparison | [Proof.lean](NLA/TR21/Proof.lean), [Reduction.lean](NLA/TR21/Reduction.lean) |

Theorem 2 is `simultaneous_group_bound`. Its event `Simultaneous` quantifies
over the entire dyadic net and scale grid before the scale is chosen.
Theorem 1 consists of `bounded_injectiveNorm_tail_le` and
`bounded_expectedInjectiveNorm_le_of_expected_max`. The latter keeps the
maximum over modes inside the expectation until Lemma 1,
`expected_max_le_fiberScale`, is applied.

## Reproduction

From this directory, use the pinned Lean 4.33.1 toolchain and mathlib
revision in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build Solution
```

[Challenge.lean](Challenge.lean) supplies the independent statement fixtures
for Comparator. `Solution` imports the proof modules directly.

The local macOS build passed on 31 December 2026. Lean accepted both exported
proofs at the frozen reviewed statement types and reported `propext`,
`Classical.choice`, and `Quot.sound` for both exports and the three estimates
in Theorems 1 and 2. Independent proof review and the isolated Linux Comparator run
are pending.

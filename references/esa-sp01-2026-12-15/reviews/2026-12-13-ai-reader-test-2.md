# AI reader test 2 of the final paper, 13 December 2026

1. **Verdict:** pass, zero marks: no missing inference to reconstruct.
2. **What was read:** all 12 pages of the same round-two revision as reader test 1: `paper.tex`, 778 lines, SHA-256
   `6a873d6750aee1d7e82c9f6fea2f3e22a6c3ee539107efb4d2e6006a8ee6df32`, whose text the final `paper/paper.tex`
   (SHA-256 `c294f12a7a560a75e05c810295365da2c9e903c1d974c0417db579ab8d3adbf3`) keeps unchanged apart from four
   removed `\newpage` lines.
3. **Who:** Codex, a second AI reading made separately from reader test 1, with no part in writing the paper. Not a
   human review.
4. **What was checked**
   - The whole paper, including both proofs of Theorem 1.2 and all seven steps of Section 3; in particular that the
     integral identity is extended by density before it is differentiated on an arbitrary vector.
   - All 18 passages changed since the merged revision, each against the statement's hypotheses (self-adjoint A,
     bounded self-adjoint V, ‖V‖ < d/2).
   - Exact checks of the examples: the sharpness example, the kernel value K(2π) = −1/(2π²), the scale of the
     bound, the unbounded example, and the frequency at the nearest point of the perturbed spectrum.
5. **What was not checked:** the quadrature for ‖K‖₁: the script was rerun and matched the saved output, as
   numerical evidence without a certified error bound.

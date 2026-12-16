# AI mathematics check of the merged paper, 13 December 2026

1. **Verdict:** correct; every derivation of the merged paper checked line by line, no gap.
2. **What was read:** the merged revision, between the first draft and the final paper: `paper.tex`, 725 lines,
   11 pages, SHA-256 `b300f35cee333c4852e30081d97e5b448b94cf9a296317ae7dcea44a5b45830a`. It already contains the
   argument for unbounded operators (Section 3). Each step was also traced to the reviewed source it was merged from.
3. **Who:** Codex, the AI agent that assembled this merged revision from two readability passes and fixed passages
   in it; this is its own check of that revision, not an independent one. Not a human review.
4. **What was checked**
   - The statement: A self-adjoint on a complex Hilbert space, possibly unbounded; two nonempty closed spectral
     sets at distance d > 0; V bounded self-adjoint with ‖V‖ < d/2; Q taken on the open d/2 window.
   - The matrix proof of Theorem 1.2 and the sharpness example A = diag(0, d), V = diag(d/2, −d/2).
   - Every step for unbounded A: domains and the maximal diagonal domain, strong continuity of the unitary groups,
     differentiation and integration of the vector identity, the density extension, the spectral sums with the
     distance a = d − v kept at equality, and the final uniform bound.
5. **What was not checked:** the historical citations and the Lean statuses quoted in the paper, which are reported
   from their sources. The final paper differs from this revision by the round-two edits made in answer to the
   round-one reading (`2026-12-13-ai-reader-test-round-one.md`); reader tests 1 and 2 read the result.

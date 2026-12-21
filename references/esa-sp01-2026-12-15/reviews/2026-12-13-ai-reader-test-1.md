# AI reader test 1 of the final paper, 13 December 2026

1. **Verdict:** pass, zero reader marks: no calculation or inference had to be reconstructed, and all ten deductions
   revised after the round-one reader test are correct.
2. **What was read:** all 12 pages of the round-two revision, against its TeX: `paper.tex`, 778 lines, SHA-256
   `6a873d6750aee1d7e82c9f6fea2f3e22a6c3ee539107efb4d2e6006a8ee6df32`. The final `paper/paper.tex` (774 lines,
   SHA-256 `c294f12a7a560a75e05c810295365da2c9e903c1d974c0417db579ab8d3adbf3`) differs only by the removal of
   four `\newpage` lines; its text is identical.
3. **Who:** Codex, an AI agent reading as a graduate student who knows the spectral theorem and Fourier inversion,
   independent of the paper's authors and of the second reader test. Not a human review.
4. **What was checked**
   - The whole paper, including the matrix proof of Theorem 1.2 and all seven steps of Section 3 for unbounded A.
   - Each of the ten revised passages, re-derived: the sine integral, the operator and adjoint bounds, the maximal
     domain and its counterexample, the compressed resolvent, the moving-difference limit, the spectral sums and
     the final decomposition.
   - Exact worked checks: the sharpness example (Q = 0, ‖P − Q‖ = 1), the unbounded example, and the scale of the
     bound at v = 0 and v = d/4.
5. **What was not checked:** the earlier estimate the paper cites as context, which is reported only; and the
   quadrature for ‖K‖₁, rerun as numerical evidence without a certified error bound.

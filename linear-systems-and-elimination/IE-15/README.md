# IE-15 — Exact small-order growth factors for rook pivoting

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Lean verified  
**Last checked:** 2026-12-27  

**Rating rationale (historical):** Hard reflects two focused finite-dimensional extremal constants within an established pivoting model; specialist impact concerns exact small-order rook-pivoting behavior.

## Lean verification — 2026-09-15

The complete exact-value resolution is **Lean verified**: $`g_{\mathrm{RP}}(3)=3`$
and $`g_{\mathrm{RP}}(4)=14/3`$. The [Lean project](lean/) proves the universal
upper bounds for every real nonsingular input, every admissible rook choice and
tie, and every intermediate active entry. Exact rational witnesses attain both
values, and the final theorem identifies the actual real suprema.

Two independent AI referees approved the exact statements before proof development
and the complete final proof afterward. The fresh Ubuntu
[verification run 35010138599, attempt 1](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/35010138599/attempts/1)
accepted all eight exports against those statements through Lean4 Comparator and
Lean's default kernel at immutable candidate
[`591690a3`](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/591690a3ca1715b61e769e7fae68cbda84565f07/linear-systems-and-elimination/IE-15/lean).
Only `propext`, `Classical.choice` and `Quot.sound` occur in the target axiom
closures. The used LeanCert certificate runs explicitly in kernel mode. The
[permanent evidence archive](lean/verification/linux-2026-09-15/) retains the
sandbox, kernel replay and rejection controls; both independent
[operational audits](lean/reviews/linux-referee-1.md)
[approved the evidence](lean/reviews/linux-referee-2.md).

**Original mathematical proof and Lean formalization:** George Stepaniants,
Department of Computing and Mathematical Sciences, California Institute of
Technology, with substantial OpenAI Codex assistance. Higham's original problem
attribution and Colbrook's separate order-five construction remain below. The
[metadata](lean/formalization.yaml) identifies the implementation and independent
AI-review roles; no external human review or official Tau Ceti endorsement is
asserted. Earlier pending-verification language is retained as dated history.

## Resolution — 2026-09-11

**Solved (affirmative exact values): $`g_{\mathrm{RP}}(3)=3`$ and $`g_{\mathrm{RP}}(4)=14/3`$.** George Stepaniants's [complete proof](solution.md), **Theorem 1 and Sections 1–5**, gives universal upper bounds and explicit rational matrices attaining both values. It covers real nonsingular matrices, every admissible rook path, all ties, and every intermediate active entry. [Proof PDF](solution.pdf) · [Standalone TeX](solution.tex).

The complete argument passed an [independent Codex-agent review](../../references/stepaniants-ie15-2026-09-11/verification/reviews/IE-15-review.md), including a separate analytic check of its central scalar inequality and exact rational witness checks. It was developed with ChatGPT/Codex; verification is independent agent review, not external human peer review or formal certification. [Authorship, scope, reproduction and branch check](../../references/stepaniants-ie15-2026-09-11/README.md). The original statement, ID, path, historical ratings and earlier audits below are retained.

<!-- colbrook-recovered -->
## Related order-five bound - 2026-09-11

Matthew J. Colbrook submitted a recovered rational $`5\times5`$ matrix with an admissible rook path of growth $`893/131`$. The [complete construction](../../references/colbrook-recovered-2026-09-11/submitted/research/rook_partial.md), [exact rerun](../../references/colbrook-recovered-2026-09-11/verification/fresh-rook-results.json), and [independent review](../../references/colbrook-recovered-2026-09-11/verification/reviews/rook-review.md) verify this finite lower bound, with ties allowed. This order-five note alone did not determine either requested order-three or order-four constant. The complete resolution above now settles both constants; the order-five construction is retained as a separate related result. See the [submission record](../../references/colbrook-recovered-2026-09-11/README.md) for the Cambridge affiliation, AI-assistance disclosure and verification limits.
<!-- /colbrook-recovered -->

## Related order-five exact-value claim — 2026-12-27

Mehmet Aytuğ Yürük’s preprint claims the exact order-five growth factor $`g_{\mathrm{RP}}(5)=(29+\sqrt{145})/6\approx6.8403`$. Theorem 1 uses real nonsingular matrices and all permitted rook pivot paths, including ties. It gives a matching upper bound for a matrix in Colbrook’s family and claims that every extremizer is equivalent to it by row and column permutations, sign changes, and nonzero scaling. The upper bound and uniqueness use author-supplied exact and interval arithmetic checks. The canonical IE-15 target concerns orders three and four. [Preprint and verification code](https://doi.org/10.5281/zenodo.25613504) · [Submission #480](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/480).

## Problem statement

All arithmetic is exact and matrices are real and nonsingular. At each step of Gaussian elimination with rook pivoting, select a nonzero entry maximal in absolute value both in its row and in its column of the active matrix. Move it to the active $`(1,1)`$ position by row and column interchanges, and form the trailing Schur complement.

For an admissible path $`\pi`$ on $`A\in\mathbb R^{n\times n}`$, let $`S_1=A,\ldots,S_n`$ be the active matrices and define

```math
\rho(A,\pi)=\frac{\max_{1\le k\le n}\|S_k\|_{\max}}{\|A\|_{\max}},
\qquad \|M\|_{\max}=\max_{i,j}|m_{ij}|,
```


```math
g_{\mathrm{RP}}(n)=\sup_{\substack{A\in\mathbb R^{n\times n}\\\det A\ne0}}\
\sup_{\pi\text{ permitted by rook pivoting}}\rho(A,\pi).
```

Determine the two exact constants $`g_{\mathrm{RP}}(3)`$ and $`g_{\mathrm{RP}}(4)`$, with matching upper and lower bounds. All admissible rook choices and ties are included. The source singles out dimensions at most four; $`g_{\mathrm{RP}}(1)=1`$ and $`g_{\mathrm{RP}}(2)=2`$ are known. The two unknown constants are counted as one problem.

Rook pivoting balances pivot-search cost and growth control. Sharp small-order constants would sharpen its finite-dimensional stability theory. General asymptotic growth estimates do not determine them; IE-11 concerns a different pivoting rule.

## References

N. J. Higham, [*Accuracy and Stability of Numerical Algorithms*, second edition](https://doi.org/10.1137/1.9780898718027), SIAM (2002), Problem 9.18, p. 193, and definition (9.15), p. 169. A. Edelman and J. Urschel, [*Some New Results on the Maximum Growth Factor in Gaussian Elimination*](https://doi.org/10.1137/23M1571903), SIMAX 45 (2024), [§6](https://arxiv.org/html/2303.04892v4). R. Shah and J. Urschel, [*Entry growth in Gaussian elimination*](https://arxiv.org/html/2608.19189v4), August 31, 2026 revision, Theorem 1.6 (=6.2).

## Earlier status check — 2026-09-08

The book's question and real-field supremum were checked directly. Searches for `rook pivoting 3x3`, `rook pivoting 2.9`, `rook pivoting 4.16`, and `rook pivoting maximum growth exact value` found no exact small-order solution. The cited 2024 large-order construction and 2026 asymptotic result do not settle this pair. The book's decimals 2.9 and 4.16 are historical numerical search outcomes, not exact values. No recent source explicitly reaffirming this particular question's openness was located.

## Audit update — 2026-09-10

Rechecked Higham's [Problem 9.18](https://pages.stat.wisc.edu/~bwu62/771/hingham2002.pdf), p. 193. Searches for exact order-three/order-four rook growth and the [2026 general pivoting bounds](https://arxiv.org/html/2608.19189v4) found no exact values. Difficulty is reduced to hard to reflect the focused finite-order target, although the global upper-bound proofs may still be substantial. The open verdict remains bounded by a historical explicit source.

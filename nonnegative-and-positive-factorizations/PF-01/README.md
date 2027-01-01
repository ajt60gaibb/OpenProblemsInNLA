# PF-01 — Exact positive semidefinite rank of subset-intersection matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Rating rationale:** Challenging because the symmetric subset structure has not yielded matching PSD-rank bounds; specialist importance reflects this explicit family’s role as a benchmark for semidefinite factorization.  
**Status:** Partially resolved  
**Area:** structured positive semidefinite factorization  
**Last checked:** 2026-12-31

## Order-eight case (Lean-verified) — 2026-12-30

Susie Lu proves in Lean that for every $`n\ge 8`$, the matrix $`M^{(n)}`$ has no factorization $`M^{(n)}_{I,J}=\mathop{\mathrm{tr}}\nolimits(A_IB_J)`$ with all factors in $`\mathbb S_+^4`$. Hence, $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})\ge 5`$ for every $`n\ge 8`$. Combined with Colbrook's upper bound, this implies:

- $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(8)})=5`$
- Each of $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(9)})`$ and $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(10)})`$ is either $`5`$ or $`6`$.

Previously, the best lower bound for $`n=7,8,9,10`$ was $`4`$. The status stays at Partially resolved, since the exact ranks for $`n=7`$ and $`n\ge 9`$ remain open.

The proof was obtained through interaction between the author and GPT-6.2, GPT-6.3, and Claude Opus 5.5, and is verified in Lean.

**Lean proof.** Folder [`pf01-n8/`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/01788306ed2541cc7b5b0589528b3debe0fd6fc7/pf01-n8) of `Susie-Lu/proofs-of-matrix-conjectures-in-lean` (Lean 4.34.1, Mathlib `d13f23b7`). Its theorem `pf01_psdRank_ge_five` is the lower bound above. The folder's [`LEAN_VERIFICATION.md`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/01788306ed2541cc7b5b0589528b3debe0fd6fc7/pf01-n8/LEAN_VERIFICATION.md) compares the Lean statement with this page and gives the reproduction log and the axiom report.

## Stronger real PSD-rank bounds — 2026-12-28

Zer0codestuff strengthens the real PSD-rank lower bound using rank
reduction and a count of sign patterns of quadratic forms. For the
rank $`k`$ of $`M^{(n)}`$, write $`T(k)=k(k+1)/2`$. The proof gives
$`T(k)\ge n+2`$ for $`k\ge9`$ and $`T(k)\ge(51/50)n`$ for $`n\ge631`$.
Asymptotically it gives $`k\ge(\sqrt{41/20}-o(1))\sqrt n`$.

The least real factor size for the full sphere slack
$`1-\langle x,y\rangle`$ on the unit sphere $`S^d`$ is
$`\lceil2\sqrt d\rceil`$. This gives an upper bound
$`\lceil2\sqrt{n-2}\rceil`$ for the discrete problem after column
complementation and scaling, and it is sharp among factorizations
that extend to the full sphere. The exact ranks for $`n\ge7`$ remain open.
[Theorems A–C](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/32ed4de96355c976b0e57d47ffaf5c9753976392/results/pf01-subset-intersection-psd-rank-reduction-and-sphere-barrier/PROOF.md) ·
[Review and replay](../../reviews/2026-12-28-research-submissions.md#pf-01).

## Further partial results — 2026-09-13

**Author:** Sidney Holden, Center for Computational Biology, Flatiron Institute, Simons Foundation. **Independent Codex AI-agent review: PASS for the new partial scope.**

For hypothetical real size-four factorizations, at most 65 of 70 factors on either side have rank one at order eight, and at most 64 of 126 at order nine. A span-five theorem for projection-valued subset sums gives mixed-rank and 252 covering constraints on the affine factor side at order nine. Exact integer and finite-field calculations establish a 90-dimensional quartic first-derivative space; a hypothetical determinant must use its nine extra directions. See Sections 2–10 of the [authored manuscript](../../references/holden-pf01-2026-09-13/paper/pf01_structural_obstructions.pdf) ([TeX](../../references/holden-pf01-2026-09-13/paper/pf01_structural_obstructions.tex)).

**Remaining question:** The exact real PSD ranks for all $`n\ge7`$ remain undetermined, including orders seven, eight and nine. These necessary conditions do not exclude every size-four factorization. The stronger prior draft bounds quoted in the manuscript are outside this independent review's scope and are not newly endorsed here. Status remains **Partially resolved**.

[Independent review and exact checks](../../references/holden-pf01-2026-09-13/verification/independent-review.md) · [Submission, verified affiliation and provenance](../../references/holden-pf01-2026-09-13/README.md). The review is informal AI-agent review; no Lean verification or external human peer review is asserted.

<!-- colbrook-factorization -->
## Partial result — 2026-09-11

**Author:** Matthew J. Colbrook, Department of Applied Mathematics and Theoretical Physics, University of Cambridge. **Independent Codex-agent review: PASS for the stated partial scope.**

The real positive semidefinite rank is exactly four for $`n=5`$ and $`n=6`$. Explicit graph factors give the general bound $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}M^{(n)}\le\lceil2\sqrt{2\lfloor(n-1)/2\rfloor}\rceil`$, and submatrix monotonicity gives a lower bound of four for every $`n\ge5`$.

**Remaining question:** The exact ranks as a function of $`n`$ remain undetermined for $`n\ge7`$. In particular, the new upper bound five at $`n=7,8`$ is not accompanied by a matching lower bound five. The finite orders remain part of this single family entry. The ratings assess that surviving question.

**Primary reference:** [complete authored PDF](../../references/colbrook-factorization-2026-09-11/manuscripts/PF-01_subset_intersection.pdf), [standalone TeX](../../references/colbrook-factorization-2026-09-11/manuscripts/PF-01_subset_intersection.tex), **Theorem 1, Corollary 5 and equation (8)**. [Independent proof review](../../references/colbrook-factorization-2026-09-11/verification/reviews/PF-01-review.md) · [Authorship and submission record](../../references/colbrook-factorization-2026-09-11/README.md). Verification is independent agent review, not external human peer review or formal certification.

<!-- /colbrook-factorization -->

## Context and notation

Write $`\mathbb S_+^k`$ for the cone of real symmetric positive semidefinite $`k\times k`$ matrices. For an entrywise nonnegative matrix $`M\in\mathbb R_+^{p\times q}`$, its **real positive semidefinite rank** is

```math
\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M)
=\min\{k\ge1:\ \exists A_1,\ldots,A_p,B_1,\ldots,B_q\in\mathbb S_+^k,\quad
M_{ij}=\mathop{\mathrm{tr}}\nolimits(A_iB_j)\ \text{for all }i,j\}.
```

This definition concerns a family of matrix factors indexed by the rows and columns of $`M`$.

## Problem statement

For each integer $`n\ge5`$, let $`\mathcal I_n`$ and $`\mathcal J_n`$ consist of the subsets of $`\{1,\ldots,n\}`$ of cardinalities $`\lfloor n/2\rfloor`$ and $`\lceil n/2\rceil`$, respectively. Define the nonnegative matrix

```math
M^{(n)}\in\mathbb R_+^{\mathcal I_n\times\mathcal J_n},
\qquad M^{(n)}_{I,J}=|I\cap J|.
```

### Question

Determine $`\mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})`$ exactly as a function of $`n`$, with real symmetric factors as defined above. The family is one problem; its individual orders are not separate catalog entries.

The source supplies the bounds

```math
\left\lceil\frac{\sqrt{1+8n}-1}{2}\right\rceil
\le \mathop{\mathrm{rank}}\nolimits_{\rm psd}(M^{(n)})
\le 2\lceil\sqrt n\rceil.
```

These matrices provide structured benchmarks for algorithms seeking small positive semidefinite factorizations.

## References

Hamza Fawzi, João Gouveia, Pablo A. Parrilo, Richard Z. Robinson, and Rekha R. Thomas, [*Positive semidefinite rank*](https://arxiv.org/html/1407.4095), Mathematical Programming **153** (2015), 133–177, §9.1, Problem 9.2. Arnaud Vandaele, François Glineur, and Nicolas Gillis, [*Algorithms for Positive Semidefinite Factorization*](https://arxiv.org/pdf/1707.07953), Computational Optimization and Applications **71** (2018), 193–219, §4.2, preprint pp. 10–11.

## Status check — 2026-09-10

Rechecked [Fawzi et al., Problem 9.2](https://arxiv.org/html/1407.4095) and [Vandaele–Glineur–Gillis, §4.2](https://arxiv.org/pdf/1707.07953), and searched by subset intersections, Johnson schemes and the problem number. The sources support the displayed real-factor bounds but not an exact formula. No later determination was located; the 2018 algorithm paper remains the latest explicit status source checked, so the later evidence is limited to this search.


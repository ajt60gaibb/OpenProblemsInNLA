# MF-15 — Critical exponent for generalized doubly nonnegative matrices

**Topic:** Positivity of conventional matrix powers.  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Rating rationale:** Challenging because nonsymmetric spectral powers require a sharp dimension-uniform positivity threshold; community impact concerns matrix functions and positive matrix dynamics.  
**Last checked:** 2026-12-26
**Status:** Partially resolved  

<!-- colbrook-matrix-functions -->
## Verified partial result — 2026-09-11

**Author:** Matthew J. Colbrook, Department of Applied Mathematics and Theoretical Physics, University of Cambridge. **Independent Codex-agent review: PASS for the stated partial results.**

The conventional critical exponent satisfies $`\mathrm{CE}_n\ge2n-4`$ for every $`n\ge3`$, already for rational entrywise nonnegative matrices with distinct positive eigenvalues. Combining this with the published upper bound gives $`\mathrm{CE}_4=4`$.

The December 2026 update below records the subsequent progress in orders five and six.

**Primary reference:** [complete authored PDF](../../references/colbrook-matrix-functions-2026-09-11/manuscripts/MF-15.pdf), [standalone TeX](../../references/colbrook-matrix-functions-2026-09-11/manuscripts/MF-15.tex), **Theorem 1 and Corollary 4**. [Independent proof review](../../references/colbrook-matrix-functions-2026-09-11/verification/reviews/MF-15-review.md) · [Authorship and submission record](../../references/colbrook-matrix-functions-2026-09-11/README.md). Verification is independent agent review, not external human peer review or formal certification.

<!-- /colbrook-matrix-functions -->

## Partial resolution — 2026-12-17

Zi-Ning Ye’s [versioned manuscript](https://doi.org/10.5281/zenodo.25258963) gives $`\mathrm{CE}_5=6`$ for the full class (Theorem 1, combined with Colbrook’s lower bound) and the sharp exponent $`7`$ for the reducible order-six class (Corollary 2). The maintainer [reported checking both arguments in issue #438](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/438#issuecomment-7782819500).

Zengchao Li’s [order-five results](https://doi.org/10.5281/zenodo.25029612) give sharp exponents 5 for the 4+1 block split and 4 for the 3+2 split (Theorems 1.1 and 2.3). Corollary 5.1 gives the sharp exponent 6 for matrices with at most six off-diagonal arcs, including a reciprocal pair. [Review in issue #437](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/437).

The matching upper bound for the unrestricted classes in orders $`n\ge6`$ remains open.

## Order-six case (Lean-verified) — 2026-12-26

Susie Lu proves in Lean that $`\mathrm{CE}_6\le 8`$: for every $`6\times 6`$ matrix $`A`$ that is entrywise nonnegative, diagonalizable, and only has nonnegative real eigenvalues, the powers $`A^t`$ are entrywise nonnegative for every real $`t>8`$. Combined with Colbrook's lower bound (Theorem 1, above), this implies $`\mathrm{CE}_6=8`$, which solves the order-six case of Question 4.7. The previous upper bound was $`\mathrm{CE}_6\le12`$ (Han–Johnson–Paparella, Theorem 3.3).

Together with $`\mathrm{CE}_3=2`$, $`\mathrm{CE}_4=4`$, and $`\mathrm{CE}_5=6`$, the answer to Question 4.7 is now yes for every $`3\le n\le6`$. The status stays at Partially resolved, since orders $`n\ge7`$ remain open.

The proof was obtained through interaction between the author and GPT-6.2 and GPT-6.3, and is verified in Lean.

**Lean proof.** Folder [`mf15-ce6/`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/1985d1fe88037a8d327cbd30b48b6d32a0d5627c/mf15-ce6) of `Susie-Lu/proofs-of-matrix-conjectures-in-lean` (Lean 4.34.1, Mathlib `d13f23b7`). Its theorem `mf15_ce6_le_eight` is the result above, and `mf15_CE6_le_eight` states $`\mathrm{CE}_6\le 8`$ for $`\mathrm{CE}_6`$ as defined on this page; Colbrook's lower bound is cited, not formalized. The folder's [`LEAN_VERIFICATION.md`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/1985d1fe88037a8d327cbd30b48b6d32a0d5627c/mf15-ce6/LEAN_VERIFICATION.md) compares the Lean statement with this page and gives the reproduction log and the axiom report.

## Problem statement

For $`n\ge3`$, let $`\mathcal G_n`$ consist of the matrices $`A\in\mathbb R^{n\times n}`$ that are entrywise nonnegative, diagonalizable, and have only nonnegative real eigenvalues. Symmetry is not assumed. If

```math
A=S\mathop{\mathrm{diag}}\nolimits(\lambda_1,\ldots,\lambda_n)S^{-1},
```

define the conventional matrix power, for $`t>0`$, by

```math
A^t=S\mathop{\mathrm{diag}}\nolimits(\lambda_1^t,\ldots,\lambda_n^t)S^{-1},
\qquad 0^t=0.
```

Let

```math
\mathrm{CE}_n=\inf\bigl\{c\ge0:
A^t\text{ is entrywise nonnegative for every }A\in\mathcal G_n
\text{ and every real }t>c\bigr\}.
```

Is $`\mathrm{CE}_n=2(n-2)`$ for every integer $`n\ge3`$?

## Why it matters

This asks for the exact dimension-dependent threshold beyond which spectral matrix powers preserve entrywise positivity in a nonsymmetric class, relevant to matrix functions and positive dynamics.

## References

- X. Han, C. R. Johnson, and P. Paparella, [The critical exponent for generalized doubly nonnegative matrices](https://arxiv.org/abs/1407.7059), *Linear and Multilinear Algebra* 65 (2017), 1035–1044, §1 for definitions, Theorem 3.3 for an upper bound, Corollary 4.5 for $`n=3`$, and Question 4.7 for the displayed formula. The conjectural $`n=4`$ case is Conjecture 4.6.
- D. Guillot, A. Khare, and B. Rajaratnam, [The critical exponent conjecture for powers of doubly nonnegative matrices](https://arxiv.org/abs/1303.4701), *Linear Algebra and its Applications* 439 (2013), 2422–2427, abstract and main theorem: resolution of the symmetric case.

## Status check

On 2026-09-08, checked the latest listed arXiv version and searched “generalized doubly nonnegative”, “critical exponent”, “2(n-2)”, “conjecture”, and 2025–2026. No resolution of Question 4.7 was located. The source proves existence of a finite threshold and $`\mathrm{CE}_3=2`$. The solved symmetric doubly nonnegative problem has threshold $`n-2`$ and concerns a smaller class; results for entrywise (Hadamard) powers concern a different operation. The special case $`n=4`$ and related integrality questions are included within this single target, not counted separately. No recent explicit reaffirmation was found.

## Audit — 2026-09-10

Rechecked [Han–Johnson–Paparella, Corollary 4.5 and Question 4.7](https://arxiv.org/pdf/1407.7059). The $`n=3`$ equality is proved; the all-dimensions formula remains posed. Generalized-DN critical-exponent searches found no later resolution. The [published record](https://doi.org/10.1080/03081087.2016.1223009) confirms the 2017 article; symmetric and entrywise-power theorems do not settle it.

## Literature update — 2026-12-24

Robert Barritz's [preprint](https://hexagonmath.org/2612.02685v1)
reduces the sharp upper bound in all orders to its diagonal version.
Writing $`\mathrm{DCE}_n`$ for the critical exponent when only diagonal
entries are tested, it proves

```math
\mathrm{CE}_n+2\le \mathrm{DCE}_{n+1}\le \mathrm{CE}_{n+1}
\qquad (n\ge3).
```

Consequently, proving the diagonal upper bound $`2n-4`$ in every
order would give the full upper bound in every order. The sharp
exponent for the general class remains open.

## Conventional powers when all cycles are long

There is an all-orders special case of the conjectured upper bound. Suppose every simple cycle of the directed graph of positive off-diagonal entries visits at least $`n-1`$ vertices. Put $`p(z)=\det(zI-A)`$, let $`p_{\bar S}`$ denote the characteristic polynomial after deleting $`S`$, and set $`D_S=\prod_{i\in S}(z-A_{ii})`$. The cofactor expansion of the $`(i,j)`$ resolvent entry sums $`w_Pp_{\bar P}/p`$ over simple paths $`P`$ from $`i`$ to $`j`$, with $`w_P`$ the product of edge weights. For $`i=j`$ take just the singleton path.

Order the vertices of a path of size $`s\le n-2`$. In $`D_Pp_{\bar P}-p`$, group permutations by the cycle $`C`$ containing the first moved path vertex, at position $`a`$. The earlier vertices are fixed, and the cycle contributes its positive edge product after subtraction. Thus

```math
\frac{p_{\bar P}}p=\frac1{D_P}+
\sum_{C\cap P\ne\varnothing}
\frac{w_C\,p_{\overline{C\cup P_{< a}}}}{pD_{P_{\ge a}}}.
```

At most one vertex remains in each numerator. Replace any $`z-A_{kk}`$ by $`(z-\rho(A))+(\rho(A)-A_{kk})`$ to cancel a Perron factor or obtain a nonnegative multiplier. For $`s\ge n-1`$ the same step applies directly to the cofactor formula. Every resulting denominator has at most $`2n-2`$ linear factors with nonnegative nodes. Applying the contour formula to $`(z+\varepsilon)^t`$ gives divided differences through order $`2n-3`$, all nonnegative for $`t>2n-4`$ by the derivative signs, even at repeated nodes. Letting $`\varepsilon\downarrow0`$ proves the bound in this class. Shorter cycles can leave higher-degree numerators.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MF-15 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

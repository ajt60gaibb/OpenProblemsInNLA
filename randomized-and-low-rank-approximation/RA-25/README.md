# RA-25 — Can unmasked Gaussian probes handle irregular sparsity?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Solved  
**Last checked:** 2027-01-01

**Rating rationale:** The same Gaussian coordinates enter several successive elimination steps. Controlling the resulting correlations would clarify when a single collection of probes can serve multiple sparsity patterns.

## Problem statement

Fix $`0<\varepsilon<1`$. Let $`s`$ be the maximum, over nonempty submatrices of a prescribed binary $`m\times n`$ mask, of the smallest row or column sum in that submatrix. Using only $`O(s\log(m+n)/\varepsilon)`$ independent standard Gaussian probes of $`A`$ and $`A^\top`$, can one return in polynomial time a matrix on the mask within $`1+\varepsilon`$ of best Frobenius error with probability $`0.9`$ for every real $`A`$?

## Relevance

A positive result would allow the same stored sketches to be reused when the pattern changes.

## References and status check

Musco & Ramesh (2026), §5, Algorithm 2 question. [arXiv 2606.12179](https://arxiv.org/abs/2606.12179).

Dense Gaussian probes suffice for exact recovery on the pattern. With off-pattern noise the approximation proof masks the probes. This question fixes the distribution and permits the logarithm.

Exact recovery gives the required zero error when the input is supported on the mask. The difficulty is preserving relative error in the presence of unrestricted off-pattern entries.

## Resolution — 1 January 2027

**Solved, affirmative.** Nima Sahraneshinsamani's [RA-25 manuscript, v2](https://github.com/snima/OpenProblemsInNLA/blob/f05edee64c14411ddcb0023cf07cad06344f8fae/research/standalone-v2/RA-25/RA-25.pdf),
§§2–3 and Lemma 2, builds on the RA-25 note by `magna2645` in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561).
Codex independently audited the fresh-batch proof. Its $`O(s\log(m+n)+s/\varepsilon)`$ probe count meets the
catalog bound for each fixed input and mask. [Submission #571](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/571).

Write $`D`$ for the off-mask energy and $`X(B)`$ for the on-mask squared
error. Fresh Gaussian regression on $`d`$ neighbors with width $`t>d+1`$
has expected squared error $`d\nu/(t-d-1)`$ for omitted energy $`\nu`$.
Conditioning on the other design columns gives the reciprocal
chi-square mean for each coefficient.

The mask graph is $`s`$-degenerate. Repeatedly remove all remaining
vertices of degree at most $`4s`$, giving $`O(\log(m+n))`$ layers.
Use an independent batch of width $`20s+2`$ per layer and regress on all
remaining neighbors, including the same layer. Commit each estimate once,
after the layer. Off-mask squares contribute noise at most twice, and
each earlier error contributes at most once. Summing gives
$`\mathbb E X(B)\le(2D+\mathbb E X(B))/4`$, hence
$`\mathbb E X(B)\le2D/3`$.

Freeze $`B`$ and subtract its products from a fresh batch of width
$`s+2+\lceil20s/\varepsilon\rceil`$. In a minimum-degree order, assign
each edge to its earlier endpoint, with at most $`s`$ design neighbors.
Omitted residual energy sums to at most $`2D+X(B)`$. Thus the corrected
output $`C`$ satisfies $`\mathbb E X(C)\le3\varepsilon D/20`$. Markov
gives $`D+X(C)\le(1+\varepsilon)^2D`$ with probability at least
$`0.9`$. The algorithm uses polynomial work and is exact when $`D=0`$.

The manuscript separately proposes $`O(s/\varepsilon+s\min\{s,\log(m+n)\})`$ probes.

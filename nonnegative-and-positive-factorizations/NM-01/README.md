# NM-01 — Polynomial-time minimum-volume decision under sufficient scattering

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Rating rationale:** Challenging because the SSC promise gives identifiability without a known polynomial optimization method; community importance reflects minimum-volume factorization in source separation and data analysis.  
**Topic:** structured matrix factorization; global optimization  
**Last checked:** 2026-12-28  
**Status:** Partially resolved  

## Exact decision with a bounded column surplus — 2026-11-27

The [bounded-surplus proof](fixed-surplus.md) gives a deterministic
polynomial-time algorithm for the exact rational threshold decision when
the number of vertices of the data hull exceeds the rank by at most a fixed
constant. The rank itself may grow. This includes every fixed bound on
$`n-r`$. It uses facet enumeration followed by approximation of the volume
of the maximum-volume inscribed ellipsoid and a rational gap bound that
also decides equality with the threshold. The argument uses the original
SSC promise and has no access to its hidden factors. The decision for an
unbounded vertex surplus remains open.

## Conditional hardness for unbounded column surplus — 2026-12-28

Zer0codestuff gives a deterministic polynomial-time reduction from
zero-versus-one-solution 3-SAT to the rational decision problem below.
Both outputs satisfy Gillis's original sufficient scattering condition
with the factors hidden. The optimal determinant is the decision
threshold in the satisfiable case and strictly greater than $`3/2`$
times the threshold in the unsatisfiable case. The construction also
gives strictly positive data and expanded scattering with
$`p^2=r-1-1/[1000(r-1)^3]`$.

Valiant–Vazirani isolation implies that a bounded-error randomized
polynomial-time decision algorithm would give
$`\mathrm{NP}\subseteq\mathrm{BPP}`$. A deterministic polynomial-time
algorithm would give $`\mathrm{NP}=\mathrm{RP}`$. The unqualified
existence question remains open.
[Reduction and proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/5e047239cd71ddb288682a35a68b9132ac245418/results/sufficiently-scattered-minimum-volume-nmf-randomized-hardness/README.md) ·
[Valiant–Vazirani](https://doi.org/10.1016/0304-3975(86)90135-0) ·
[Review and replay](../../reviews/2026-12-28-research-submissions.md#nm-01).

## Reviewed partial progress — 2026-09-13

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) supplies [round-two partial results](../../references/holden-nm01-round2-2026-09-13/nm01_round2.pdf), with [verified affiliation and source provenance](../../references/holden-nm01-round2-2026-09-13/README.md).

Theorem 2.3 gives conditional exact factor recovery using an exact decision/value oracle on the stronger SSC subclass. Theorems 3.1–3.2 show weak-SSC diagonal rigidity and a punctured interval of projective probes outside the entire original promise. Theorem 4.5 and Corollary 4.7 give all-degree input-preordering SOS obstructions and exponential sizes for standard dense levels. These results neither supply the missing oracle nor exclude all polynomial algorithms, general SDPs or sparse lifts.

A separate [independent informal Codex AI-agent review](../../references/holden-nm01-round2-2026-09-13/independent-review.md) checks the stated partial scopes. The full rational-input decision problem below remains open; no full resolution, external human peer review or formal verification is asserted. No Lean verification was performed. The original weaker SSC promise and computational model are unchanged.

## Context and notation

For $`H\in\mathbb R_+^{r\times n}`$, let
$`\mathop{\mathrm{cone}}\nolimits(H)=\{Hy:y\in\mathbb R_+^n\}`$ and let $`e_d`$ be the
all-ones vector in $`\mathbb R^d`$. Here **SSC** means
the precise version in Gillis's Definition 4.15:

```math
\mathcal C_r=\{x\in\mathbb R_+^r:
e_r^Tx\geq\sqrt{r-1}\|x\|_2\}\subseteq\mathop{\mathrm{cone}}\nolimits(H),
```

and every orthogonal $`Q\in\mathbb R^{r\times r}`$ satisfying
$`\mathop{\mathrm{cone}}\nolimits(H)\subseteq\mathop{\mathrm{cone}}\nolimits(Q)`$ is a permutation
matrix. Some later sources use a stronger second condition involving the
boundary of the dual cone; that condition is not substituted here.

For $`X\in\mathbb R^{m\times n}`$ and $`r=\mathop{\mathrm{rank}}\nolimits(X)`$, the
minimum-volume problem considered here is

```math
\min_{W\in\mathbb R^{m\times r},\ H\in\mathbb R_+^{r\times n}}
\det(W^TW)
\quad\text{subject to}\quad
X=WH,\qquad e_r^TH=e_n^T.\tag{MV}
```

In particular, $`W`$ is unrestricted in sign and the **columns** of $`H`$ sum
to one. This is min-vol NMF (1), Definition 4.42 of the book.

## Problem statement

Consider the following rational-input decision version of minimum-volume
optimization. The input is $`X\in\mathbb Q^{m\times n}`$, an integer
$`2\leq r\leq\min(m,n)`$, and $`\tau\in\mathbb Q_{\geq0}`$, with the promise
that $`\mathop{\mathrm{rank}}\nolimits(X)=r`$ and that there exist real factors
$`X=W_\star H_\star`$ feasible for (MV) with $`H_\star`$ satisfying SSC.
These factors are not supplied. Decide whether

```math
\exists W\in\mathbb R^{m\times r},\ H\in\mathbb R_+^{r\times n}:
\quad X=WH,\quad e_r^TH=e_n^T,\quad\det(W^TW)\leq\tau.
```

Does a polynomial-time algorithm exist, with time measured in the total
binary input length? Randomization is allowed with success probability at
least $`2/3`$ on every promised input. The algorithm must run in polynomial
time on all inputs but need only answer correctly on promised inputs.
Checking the SSC promise is not part of the task. This decision formulation
fixes the computational model of the book's polynomial-solvability
conjecture; it does not assert an equivalence with exact factor recovery.

## References

Fu, Huang, Sidiropoulos, and Ma,
[*Nonnegative Matrix Factorization for Signal and Data Analytics: Identifiability,
Algorithms, and Applications*](https://doi.org/10.1109/MSP.2018.2877582),
IEEE Signal Processing Magazine **36**(2), 59–80 (2019), §VIII;
[accepted manuscript](https://arxiv.org/abs/1803.01257).
This earlier discussion asks whether additional practical assumptions can make
NMF and volume-minimization problems solvable with high probability. It motivates
the solvability question; it does not state the precise rational-input SSC
promise problem formulated above.

Gillis, [*Nonnegative Matrix Factorization*](https://doi.org/10.1137/1.9781611976410),
§4.3.3.6, pp. 148–149, with Definitions 4.15 and 4.42 and Theorem 4.43;
[author-hosted book](https://orbi.umons.ac.be/bitstream/20.500.12907/42337/1/NMFbook_SIAM_reprint.pdf).
Barbarino, Gillis, and Saha,
[*Robustness of Minimum-Volume Nonnegative Matrix Factorization under an Expanded Sufficiently Scattered Condition*](https://arxiv.org/html/2511.04291v1),
§5, final research question.

## Status check — 2026-09-10

Rechecked [Barbarino–Gillis–Saha, §5](https://arxiv.org/html/2511.04291v1), and searched for minimum-volume NMF complexity under sufficient scattering. The paper still asks about polynomial solvability even under its stronger p-SSC assumption; its robustness results assume a global optimum. No algorithm for the displayed rational decision promise was located. [Gillis–Luce](https://arxiv.org/abs/2402.06019) studies checking SSC itself, which is excluded from this promised-input task.


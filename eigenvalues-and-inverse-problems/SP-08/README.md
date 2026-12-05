# SP-08 — Rank-two maximizers of spectral spread on an entry interval

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-05

**Rating rationale:** Challenging reflects an all-dimensions rank structure for global spread maximizers; community impact is an extremal spectral problem for entry-bounded symmetric matrices.

## Submitted continuation — 3 December 2026 (updated 5 December 2026)

Nima Sahraneshinsamani submits a continuation package extending the dimension-eight resolution across general dimensions and parameter regimes in the [companion repository](https://github.com/snima/sp08-perron-moment-continuations/tree/95ab9eb0de74744afa2b1d9674a974b7d7c3606b) and [manuscript](https://github.com/snima/sp08-perron-moment-continuations/blob/95ab9eb0de74744afa2b1d9674a974b7d7c3606b/paper.pdf). Together with exact rational and interval-arithmetic certificates in `certificates/`, the submission establishes:

1. **Global Perron–Moment upper bound ($`-1 \le a \le (\sqrt{17}-3)/2`$, all $`n \ge 2$`):** Writing $`A = J_n - \beta H`$ with $`\beta = 1 - a`$ and $`H \in [0,1]^{n\times n}_{\text{sym}}`$, symbolic identities verified in `verify_sp08_perron_moment_all_n.py` prove $`s(A) \le 2n/\sqrt{3+a}`$ for every $`n \ge 2`$ and all $`\beta \in [(5-\sqrt{17})/2, 2]`$ (including $`a = 0`$), together with the residual-kernel inequality $`\langle \mathbf{1}, K\mathbf{1}\rangle \ge 2p^2 - p^3/v`$.
2. **Uniform three-contact barrier and 3-ball collapse ($`-1 \le a < 1$`):** `verify_sp08_three_contact_collapse_all_a.py` proves $`\min_{i,j} \cos^2(\theta_i(a)+\theta_j(a)) = 1/28 > \sin^2(2/13)`$ for all $`a \in [-1,1)`$, collapsing every admissible measure supported inside three uniform balls $`U_{r,3}^+(a)`$ ($`r = 1/13`$) onto Face `(2, 1, 0)` with zero loss of spread, together with the variance bound $`1 - (\int b_0\,d\sigma_A)^2 > 1/(9n)`$.
3. **Discrete Face `(2, 1, 0)` optimality and finite orders $`n = 8, 9, 10, 11`$:** `verify_sp08_face210_discrete_all_a.py` certifies discrete optimality of Face `(2, 1, 0)` for all $`-1 \le a < 1`$ and $`n \ge 9`$ (and all $`n \ge 2`$ on $`-1 \le a \le 0`$) via 22 exact rational Bernstein boxes, while `verify_sp08_all_a_n8_n9.py` and `verify_sp08_n10_n11.py` provide exact rational characteristic-pencil certificates for $`n = 8, 9, 10, 11`$ across the entire interval $`-1 \le a < 1`$.
4. **Rigorous explicit $`N_0(a)`$ stability-to-collapse bridge ($`-9/10 \le a \le 11/20$`):** `verify_sp08_explicit_n0_bridge.py` combines SymPy-verified perturbed Perron–Moment and negative-definite Frobenius-tail identities ($`E_p = E(M) - \beta\epsilon`$, $`Q_p = Q(M) - \beta(3-\beta)\epsilon`$, closed-form multipliers $`\mu_1(a) = \sqrt{2/(3+a)}`$, $`\mu_2(a) = \sqrt{(4+2a)/(3+a)}`$) with outward-rounded `mpmath.iv` 2D mean-value interval enclosures (74,246 boxes over 9 contiguous subintervals covering $`[-9/10, 11/20]`$, with zero grid sampling) to certify $`\inf_{\theta \notin U_{1/13,3}^+(a)} D_a(\theta) > 0`$ and explicit thresholds $`n \ge N_0(a)`$ trapping every discrete maximizer into $`U_{1/13,3}^+(a)`$ (e.g. $`N_0(-1/2) = 5{,}876{,}479{,}639`$, $`N_0(0) = 15{,}813{,}067{,}035`$, $`N_0(1/2) = 188{,}699{,}520{,}227`$, and uniform interval thresholds across $`[-9/10, 11/20]`$).

Status remains **Partially resolved**: the continuous bound on $`(\sqrt{17}-3)/2 < a < 1`$, the uncertified boundary strips $`(-1, -9/10)`$ and $`(11/20, (\sqrt{17}-3)/2)`$, and the intermediate finite window $`12 \le n < N_0(a)`$ remain open. Independent integration review and PDF regeneration (`python3 tools/render_problems.py SP-08`) are pending.

## Reviewed continuation — 16 November 2026

Nima Sahraneshinsamani supplies a certified resolution of the Fallat–Xing conjecture in dimension eight ($`n=8`$) across the entire parameter range $`-1\le a< 1`$, establishing that the two-block rank-two family $`B_{8, k}(a)`$ attains the maximal spectral spread. The [resolution package](https://github.com/snima/sp08-dimension-eight/tree/cf035d2d7ff9db0b0a16471891fe413bd59281ef) and [manuscript](https://github.com/snima/sp08-dimension-eight/blob/cf035d2d7ff9db0b0a16471891fe413bd59281ef/paper.pdf), Sections 2, 4 and 5, combine a Stiefel-manifold density proof of the signed-threshold reduction, eigenvalue analysis on $`[-1, -97/100]`$, an exact convexity chord-tangent enclosure over 15 contiguous rational subintervals on $`[-97/100, 499/500]`$, and a near-one quadratic gap analysis on $`[499/500, 1)`$. The package certifies the rational-node bounds by integer shifted characteristic-polynomial positivity and fraction-free Bareiss positive-definiteness.

In addition, general-dimension results include the sharp all-runs spectral deficit theorem for signed-threshold sign matrices $`S`$ with $`r \ge 2`$ sign runs, giving $`s(S)^2 \le 2n^2 - \Delta_r`$ with $`\Delta_r := 2r^2 - 4\csc^2(\pi/(2r))`$, a signed-chain telescoping decomposition $`K_\varepsilon = H \mathop{\mathrm{diag}}\nolimits(\beta) H^T`$ determining the inertia of threshold kernels, and a widening of the unrestricted left boundary strip to $`-1 \le a \le -1 + (7\sqrt{2}-1)/n^2`$ for $`n\ge7`$.

An [independent informal Codex AI-agent integration review](../../references/sahraneshinsamani-sp08-2026-11-16/review.md) checked the dimension-eight argument, reran all 1,048,128 integer positive-definiteness tests at the 16 nodes, all 30 rational chord-tangent inequalities and the 32,768-pattern near-one checker, and supplied the omitted constant-sign case in the elementary left-strip partition. The earlier reviewed Holden strip also covers $`[-1,-97/100]`$.

Status remains **Partially resolved**: arbitrary dimensions $`n \ge 9`$ remain open outside the boundary strips.


## Reviewed continuation — 13 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) supplies a proof for the unrestricted strip $`-1\le a\le-1+(1+\sqrt2)/n^2`$ in every dimension, with a rank-two endpoint maximizer. The [continuation report](../../references/holden-continuations-2026-09-13/SP-08/report.pdf), Theorems 1–2 and the boundary-strip proof, also bounds all endpoint matrices whose centered sign matrix has rank at most two. Its nonnegative-parameter case includes exact rational polynomial-positivity certificates.

Status remains **Partially resolved**: outside the strip, arbitrary centered sign matrices of rank at least three remain untreated. Rank at most two for the centered sign matrix is not a hypothesis available for every maximizer.

The [independent informal Codex AI-agent review](../../references/holden-continuations-2026-09-13/verification/SP-08/review.md) records its accepted scope and checks. [Submission, original package, reproduction and verified affiliation](../../references/holden-continuations-2026-09-13/README.md). This is not external human peer review or formal verification; no Lean verification was performed.


## Further partial results — 12 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) supplies [a signed-threshold reduction and exact certificates](../../references/holden-spectral-2026-09-12/SP-08/proof.md) proving maximum spreads $`\sqrt{73}`$, $`\sqrt{133}`$, and $`\sqrt{161}`$ for $`(n,a)=(8,1/2),(10,0),(11,0)`$, respectively. Explicit rank-two endpoint matrices attain each bound. These finite cases supplement the previously cited ranges; they do not prove the conjecture for all $`n`$ and $`a`$.

The partial results passed an [independent informal Codex AI-agent audit](../../references/holden-spectral-2026-09-12/verification/SP-08-review.md), including exact certificate and coverage checks. Status remains Partially resolved; the remaining dimensions and interval parameters are unresolved. [Submission, certificate reproduction and verified affiliation](../../references/holden-spectral-2026-09-12/README.md). No novelty, external human peer review or formal verification is claimed.


## Problem statement

For an integer $`n\ge2`$ and $`a\in[-1,1)`$, let

```math
\mathcal S_n[a,1]=\{A\in\mathbb R^{n\times n}:A=A^T,\ a\le A_{ij}\le1
\text{ for all }i,j\}.
```

The spread of $`A`$ is $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$.
The Fallat–Xing conjecture asserts that there exists a matrix $`B`$ of rank
exactly two, every entry of which belongs to $`\{a,1\}`$, such that

```math
s(B)=\max_{A\in\mathcal S_n[a,1]}s(A).
```

All diagonal entries are free to vary within the same interval as the
off-diagonal entries. The assertion concerns existence of a rank-two maximizer;
it does not assert that every maximizer has rank two. The normalization
$`[a,1]`$, $`-1\le a<1`$, is the source's reduction of the arbitrary nondegenerate
real-interval problem. All dimensions and intervals form one problem.

## Why it matters

The conjecture reduces an eigenvalue optimization over a full symmetric
matrix family to a low-rank extremizer. It sharpens spectral bounds obtainable
from entrywise uncertainty alone.

## References

S. M. Fallat and Y. Xing, [*On the spread of certain normal matrices*](https://doi.org/10.1080/03081087.2012.703189), Linear
and Multilinear Algebra 60 (2012), 1391–1407, §2. N. J. Calkin, R. M. Corless,
L. Gonzalez-Vega, J. R. Sendra, and J. Sendra,
[*On the maximal spread of symmetric Bohemian matrices*](https://arxiv.org/abs/2510.15919),
2025, §1 (displayed Fallat–Xing conjecture), §§3.2, 7–8, and §10.

## Earlier status check — 2026-09-08

Version 1 of the 2025 paper is the latest listed version checked. It proves
the conjecture for all $`a\in(-1,1)`$ when $`2\le n\le7`$, and for $`a=0`$
when $`2\le n\le8`$ or $`3`$ divides $`n`$. The case $`a=-1`$ was already proved
by Zhan. Its conclusion explicitly records a gap in the authors' attempted
general proof. The [authors' supporting repository](https://github.com/rcorless/BohemianSpread)
confirms the finite computational ranges. Searches for `Fallat Xing spread
conjecture proof 2026` and later maximal-spread papers found no general
resolution. Restricting entries to interval endpoints alone is already known
and is not counted separately.

## Audit update — 2026-09-10

Rechecked [Corless and collaborators](https://arxiv.org/html/2510.15919), especially the proved cases and conclusion. The conjecture holds for all displayed interval parameters through order seven, with additional $`a=0`$ dimensions, but the general all-orders statement remains open. Spread/rank-two searches found no subsequent completion. The status now explicitly records these substantive proved ranges rather than describing the entire entry simply as open.

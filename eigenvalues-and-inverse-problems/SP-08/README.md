# SP-08 — Rank-two maximizers of spectral spread on an entry interval

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Lean verified  
**Last checked:** 2026-12-20

**Rating rationale:** Challenging reflects an all-dimensions rank structure for global spread maximizers; community impact is an extremal spectral problem for entry-bounded symmetric matrices.

## Resolution — 19 December 2026

**Lean verified.** Ezzeri Esa, [*Rank-two maximizers of spectral spread on an entry interval*](../../references/esa-sp08-2026-12-19/paper.pdf),
Theorem 1 (p. 2; proof pp. 2–23), proves the conjecture for every $`n\ge2`$ and $`-1\le a<1`$ in one argument,
with no search over orders, matrices or parameter intervals. The maximum spread is attained by the all-ones matrix
with a $`k\times k`$ principal block of $`a`$'s, for every integer $`k`$ nearest to $`n/(3+a)`$, and

```math
\max_{A\in\mathcal S_n[a,1]}s(A)^2=\frac{4n^2}{3+a}-(1-a)(3+a)\,\mathop{\mathrm{dist}}\nolimits\Bigl(\frac{n}{3+a},\mathbb Z\Bigr)^2 .
```

That matrix has rank two and entries in $`\{a,1\}`$. Interlacing handles $`-1< a\le0`$ (Section 2), and two
values of a resolvent with a finite exchange of runs handle $`0< a<1`$ (Section 3). The comparisons build on
S. Holden's 13 September report and N. Sahraneshinsamani's Perron moment approach, both recorded below. The paper
also finds every maximizer; that classification is proved in the paper only and is not needed for the answer.

The written argument passed an informal AI audit: a line-by-line referee review that found no issue. There has
been no external human peer review. The ratings shown are historical.
[Paper, audit, source files and AI disclosure](../../references/esa-sp08-2026-12-19/README.md).

## Lean proof and verification evidence

Added 19 December 2026. The public Lean repository is
[`savarin/NLA-SP-08-rank-two-spread-maximizers`, revision `bd6e489`](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/tree/bd6e489b8948c6218c4b1066911751756d01cc3a),
with toolchain `leanprover/lean4:v4.37.0-rc1` ([lean-toolchain](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/blob/bd6e489b8948c6218c4b1066911751756d01cc3a/lean-toolchain)) and mathlib commit
`31ce06ea`, pinned in full in [lake-manifest.json](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/blob/bd6e489b8948c6218c4b1066911751756d01cc3a/lake-manifest.json).

The trusted statement is [`lean/Challenge.lean`](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/blob/bd6e489b8948c6218c4b1066911751756d01cc3a/lean/Challenge.lean), which imports only mathlib.
The result declarations, proved in [`lean/Solution.lean`](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/blob/bd6e489b8948c6218c4b1066911751756d01cc3a/lean/Solution.lean), are

- `NLA.SP08.rank_two_maximizer`
- `NLA.SP08.exact_maximum`

Their correspondence with the original target:

- **Matrices.** Real $`n\times n`$ matrices with `IsHermitian`, which over $`\mathbb R`$ is symmetry.
  `EntriesInInterval a A` asks $`a\le A_{ij}\le1`$ for every $`i,j`$, the diagonal included.
- **Spread.** `spread A hA` is the supremum minus the infimum of the eigenvalues; for $`n\ge2`$ these are
  $`\lambda_{\max}(A)`$ and $`\lambda_{\min}(A)`$.
- **Assertion.** `rank_two_maximizer`: for every $`n\ge2`$ and $`-1\le a<1`$ there is a symmetric $`B`$ in the box
  with `B.rank = 2` and every entry equal to $`a`$ or $`1`$, whose spread is at least that of every symmetric matrix
  in the box. This is the original existence assertion as stated.
- **Maximum.** `exact_maximum` adds the squared maximum `maxSpreadSq n a`, the formula above with the distance to
  the integers written as $`|x-\mathop{\mathrm{round}}\nolimits(x)|`$; a nearest block size exists and lies in $`[1,n-1]`$; and
  the block matrix attains the maximum for every nearest size, ties included.

Esa’s Lean declarations cover existence and the exact maximum under the original assumptions. Lu’s interval proofs below also formalize the classification of all maximizers on their respective ranges.
Claude Opus 5.5 compared these definitions and quantifiers with the question.

Reproduction, from the repository root:

- `lake exe cache get && lake build`
- `uv run scripts/check_boundary.py`
- `bash scripts/run_comparator.sh` (Comparator with the NanoDa and Lean kernels; `LOCAL=1` outside Linux)
- `bash scripts/negative_control.sh` (must reject rank 3 in place of rank 2)

The local verification record is
[`verification/2026-12-19-b8b78f2/`](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/tree/bd6e489b8948c6218c4b1066911751756d01cc3a/verification/2026-12-19-b8b78f2)
in the repository: on 19 December 2026, on macOS, a build with the project's outputs removed first (7,111 jobs)
and the boundary check passed. The author’s separate Comparator transcript records acceptance by both kernels
with the sandbox disabled. Its rank-three negative control was rejected. The public verification
record is GitHub Actions run [50523822733](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/actions/runs/50523822733) on revision `bd6e489`,
19 December 2026, 18:29–18:47 UTC: the build completed (7,111 jobs), the boundary check passed all five checks,
and the transitive axiom check reports only `propext`, `Classical.choice` and `Quot.sound` for both declarations.
No `sorry`, custom axiom or native execution supports the theorems. This update relies on those records; the
catalog did not rerun the checks.
[AI disclosure](../../references/esa-sp08-2026-12-19/README.md#ai-disclosure).

## Lean-checked upper interval — 18 December 2026

Susie Lu's [pinned proof](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/c2a19b5991b2e1445bd6d91eafd6de7dc2732abe/sp08-tail) establishes the conjecture for every real $`a`$ with $`43/50< a< 1`$ and every order $`n\ge 2`$, with free diagonal.

**Setup.** Let $`\mathcal S_n[a,1]`$ be the set of real symmetric $`n\times n`$ matrices whose entries, the diagonal included, all lie in $`[a,1]`$, and let $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$ denote the spread of a matrix $`A`$. For $`0\le k\le n`$, let $`S_{n,k}(a)`$ be the all-ones $`n\times n`$ matrix with its leading $`k\times k`$ principal block replaced by $`a`$'s, and let $`Z_{n,k}(a)=n^2+(1-a)\bigl(2nk-(3+a)k^2\bigr)`$, so that $`s(S_{n,k}(a))=\sqrt{Z_{n,k}(a)}`$.

**Theorem (Lean-verified).** Consider any $`43/50< a< 1`$ and $`n\ge 2`$. Let $`k`$ be any block size maximizing $`Z_{n,k}(a)`$ over $`0\le k\le n`$; these are the integers nearest $`n/(3+a)`$, so there is one such $`k`$, or two tied ones when $`n/(3+a)`$ is a half-integer, and both then give the same spread. Then:

1. **Maximum spread:** The maximum spread among all matrices in $`\mathcal S_n[a,1]`$ is $`\sqrt{Z_{n,k}(a)}`$.
2. **Maximizers:** A matrix achieves the maximum spread if and only if it is a simultaneous row–column permutation of $`S_{n,k}(a)`$. When $`n/(3+a)`$ is a half-integer, the maximizers are the permutations of $`S_{n,k}(a)`$ for both values of $`k`$.
3. **Rank 2:** Every maximizer has rank two.

In Lean these are `sp08_tail_fallatXing` (the conjecture exactly as this page states it) and `sp08_tail` (the stronger exact form above).

The proof formalizes Biborski's endpoint theorem and uses no other input, so it does not rely on any hypotheses. The author's [build log](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/c2a19b5991b2e1445bd6d91eafd6de7dc2732abe/sp08-tail/VERIFICATION.log) reports only `propext`, `Classical.choice`, and `Quot.sound`. [Reproduction and AI disclosure](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/c2a19b5991b2e1445bd6d91eafd6de7dc2732abe/sp08-tail/LEAN_VERIFICATION.md).

On 18 December this result closed the last range left by the earlier work. Together those results established the full conjecture, with both of Lu’s interval proofs checked in Lean.

## López-Alfonso’s finite-order and nonnegative-strip results — 7 December 2026

Oscar López-Alfonso’s [small-order preprint, Theorem 1.2](https://doi.org/10.5281/zenodo.24712110) gives the maximum spread for every $`8\le n\le20`$ and $`-1\le a<1`$. It classifies every maximizer for $`a>-1`$. The endpoint $`a=-1`$ includes additional maximizers. The independent replay regenerated the candidate matrices and exact comparisons for orders 8 through 14. It checked the reduced-word counts, exact filters, and archived chunk coverage through order 20. The per-matrix comparisons in orders 15 through 20 rely on the archived runs.

The [large-order preprint, Theorem 1.1](https://doi.org/10.5281/zenodo.24731131) gives the maximum spread and classifies the maximizers for $`n\ge21`$ and $`0< a\le43/50`$. An extremizer is the all-ones matrix with a $`k\times k`$ principal block of entries $`a`$, with $`k`$ nearest to $`n/(3+a)`$. Corollary 1.2 gives the maximum value at $`a=0`$ by continuity. The independent Arb replay passed all four certificate checks, including 7,826,054 boxes in 86 consecutive parameter intervals.

These results overlap the earlier dimension-eight work credited below. At that stage the full target was **Partially resolved**. [Review and replay details](../../references/lopez-alfonso-sp08-2026-12-07/review.md) · [Author’s submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/421).

## Reviewed continuation — 3 December 2026 (updated 5 December 2026)

Nima Sahraneshinsamani submits a continuation package extending the dimension-eight resolution across general dimensions and parameter regimes in the [companion repository](https://github.com/snima/sp08-perron-moment-continuations/tree/9937d10b31801552228f964ac5ca938158b1b88c) and [manuscript](https://github.com/snima/sp08-perron-moment-continuations/blob/9937d10b31801552228f964ac5ca938158b1b88c/sp08-perron-moment.pdf). Together with exact rational and interval-arithmetic certificates in `certificates/`, the submission establishes:

1. **Global Perron–Moment upper bound.** For every integer $`n \ge 2`$ and every $`a \in [-1,(\sqrt{17}-3)/2]`$, the spectral spread satisfies $`s(A) \le 2n/\sqrt{3+a}`$. Write $`A=J_n-\beta H`$ with $`\beta=1-a`$ and symmetric $`H`$ with entries in $`[0,1]`$. The companion proof checks the Perron–Moment identities and the residual-kernel inequality $`\langle \mathbf{1},K\mathbf{1}\rangle \ge 2p^2-p^3/v`$.
2. **Uniform three-contact barrier and 3-ball collapse.** For $`a\in[-1,1)`$, the squared contact cosines satisfy $`\min_{i,j}\cos^2(\theta_i(a)+\theta_j(a))\ge1/28>\sin^2(2/13)`$. Measures supported in the three balls of radius $`1/13`$ can be collapsed onto Face (2, 1, 0) without loss of spread. When a vertex has radius at most one half, the variance deficit exceeds $`1/(9n)`$.
3. **Discrete face optimality and finite orders.** The [discrete-face verifier](https://github.com/snima/sp08-perron-moment-continuations/blob/9937d10b31801552228f964ac5ca938158b1b88c/certificates/verify_sp08_face210_discrete_all_a.py) uses 22 rational Bernstein boxes for Face (2, 1, 0). It covers $`-1\le a<1`$ when $`n\ge9`$ and $`-1\le a\le0`$ when $`n\ge2`$. Exact characteristic-pencil certificates cover the full parameter interval in [orders 8 and 9](https://github.com/snima/sp08-perron-moment-continuations/blob/9937d10b31801552228f964ac5ca938158b1b88c/certificates/verify_sp08_all_a_n8_n9.py) and [orders 10 and 11](https://github.com/snima/sp08-perron-moment-continuations/blob/9937d10b31801552228f964ac5ca938158b1b88c/certificates/verify_sp08_n10_n11.py).
4. **Continuous angular gap ($`-9/10 \le a \le 11/20`$):** The companion checker uses outward-rounded interval arithmetic to bound $`D_a(\theta)`$ strictly above $`2^{-12}`$ outside the three contact balls uniformly across this closed parameter interval. Turning that gap into an explicit size threshold requires a quantified finite-dimensional trapping argument.

At that stage the status was **Partially resolved**. This continuation gives a global continuous upper bound on the stated Perron–Moment parameter range and exact discrete results in the stated cases.

The seven companion certificate programs were replayed. An independent
[exact Bernstein comparison](../../references/sahraneshinsamani-sp08-2026-12-03/verify_two_cliques.py)
covers the positive semidefinite deficit cases omitted from the finite-order
enumerations. In the signed-threshold family these have at most two nonzero
clique blocks. The checker tests all pairs of clique sizes at each order
from 8 through 11.

## Reviewed continuation — 16 November 2026

Nima Sahraneshinsamani supplies a certified resolution of the Fallat–Xing conjecture in dimension eight ($`n=8`$) across the entire parameter range $`-1\le a< 1`$, establishing that the two-block rank-two family $`B_{8, k}(a)`$ attains the maximal spectral spread. The [resolution package](https://github.com/snima/sp08-dimension-eight/tree/cf035d2d7ff9db0b0a16471891fe413bd59281ef) and [manuscript](https://github.com/snima/sp08-dimension-eight/blob/cf035d2d7ff9db0b0a16471891fe413bd59281ef/paper.pdf), Sections 2, 4 and 5, combine a Stiefel-manifold density proof of the signed-threshold reduction, eigenvalue analysis on $`[-1, -97/100]`$, an exact convexity chord-tangent enclosure over 15 contiguous rational subintervals on $`[-97/100, 499/500]`$, and a near-one quadratic gap analysis on $`[499/500, 1)`$. The package certifies the rational-node bounds by integer shifted characteristic-polynomial positivity and fraction-free Bareiss positive-definiteness.

In addition, general-dimension results include the sharp all-runs spectral deficit theorem for signed-threshold sign matrices $`S`$ with $`r \ge 2`$ sign runs, giving $`s(S)^2 \le 2n^2 - \Delta_r`$ with $`\Delta_r := 2r^2 - 4\csc^2(\pi/(2r))`$, a signed-chain telescoping decomposition $`K_\varepsilon = H \mathop{\mathrm{diag}}\nolimits(\beta) H^T`$ determining the inertia of threshold kernels, and a widening of the unrestricted left boundary strip to $`-1 \le a \le -1 + (7\sqrt{2}-1)/n^2`$ for $`n\ge7`$.

An [independent informal Codex AI-agent integration review](../../references/sahraneshinsamani-sp08-2026-11-16/review.md) checked the dimension-eight argument, reran all 1,048,128 integer positive-definiteness tests at the 16 nodes, all 30 rational chord-tangent inequalities and the 32,768-pattern near-one checker, and supplied the omitted constant-sign case in the elementary left-strip partition. The earlier reviewed Holden strip also covers $`[-1,-97/100]`$.

At that stage the status was **Partially resolved**: arbitrary dimensions $`n \ge 9`$ were still open outside the boundary strips.


## Reviewed continuation — 13 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) supplies a proof for the unrestricted strip $`-1\le a\le-1+(1+\sqrt2)/n^2`$ in every dimension, with a rank-two endpoint maximizer. The [continuation report](../../references/holden-continuations-2026-09-13/SP-08/report.pdf), Theorems 1–2 and the boundary-strip proof, also bounds all endpoint matrices whose centered sign matrix has rank at most two. Its nonnegative-parameter case includes exact rational polynomial-positivity certificates.

At that stage the status was **Partially resolved**: outside the strip, arbitrary centered sign matrices of rank at least three were still untreated. Rank at most two for the centered sign matrix is not a hypothesis available for every maximizer.

The [independent informal Codex AI-agent review](../../references/holden-continuations-2026-09-13/verification/SP-08/review.md) records its accepted scope and checks. [Submission, original package, reproduction and verified affiliation](../../references/holden-continuations-2026-09-13/README.md). This is not external human peer review or formal verification; no Lean verification was performed.


## Further partial results — 12 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) supplies [a signed-threshold reduction and exact certificates](../../references/holden-spectral-2026-09-12/SP-08/proof.md) proving maximum spreads $`\sqrt{73}`$, $`\sqrt{133}`$, and $`\sqrt{161}`$ for $`(n,a)=(8,1/2),(10,0),(11,0)`$, respectively. Explicit rank-two endpoint matrices attain each bound. These finite cases supplement the previously cited ranges; they do not prove the conjecture for all $`n`$ and $`a`$.

The partial results passed an [independent informal Codex AI-agent audit](../../references/holden-spectral-2026-09-12/verification/SP-08-review.md), including exact certificate and coverage checks. The status at that stage was Partially resolved, with other dimensions and intervals still open. [Submission, certificate reproduction and verified affiliation](../../references/holden-spectral-2026-09-12/README.md). No novelty, external human peer review or formal verification is claimed.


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

## Lean-checked nonpositive interval — 16 December 2026

Susie Lu's [pinned proof](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/c246163f3ab4c0a5df90ddca3cdec311ebecc601/sp08-negative) establishes `sp08_negative_fallatXing` for every $`n\ge2`$ and $`-1< a\le0`$ with free diagonal. `sp08_negative` gives the exact spread $`\sqrt{n^2+(1-a)(2nk-(3+a)k^2)}`$ for $`k`$ nearest to $`n/(3+a)`$. Up to simultaneous permutation, every maximizer is all ones with a $`k\times k`$ block of $`a`$'s, including both nearest sizes in a tie.

The proof formalizes Nima Sahraneshinsamani's Perron–Moment bound and Biborski's endpoint theorem. The author's [14 December build log](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/c246163f3ab4c0a5df90ddca3cdec311ebecc601/sp08-negative/VERIFICATION.log) reports only `propext`, `Classical.choice` and `Quot.sound` for both exports. [Reproduction and AI disclosure](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/c246163f3ab4c0a5df90ddca3cdec311ebecc601/sp08-negative/LEAN_VERIFICATION.md) · [Submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/449).

As of 16 December, Zhan’s endpoint theorem and the earlier results left the range $`n\ge21`$ and $`43/50< a<1`$.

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

Rechecked [Corless and collaborators](https://arxiv.org/html/2510.15919), especially the proved cases and conclusion. The conjecture holds for all displayed interval parameters through order seven, with additional $`a=0`$ dimensions, and the general all-orders statement was still open at that check. Spread/rank-two searches found no subsequent completion. The status now explicitly records these substantive proved ranges rather than describing the entire entry simply as open.

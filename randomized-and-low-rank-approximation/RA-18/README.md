# RA-18 — The Goreinov–Tyrtyshnikov–Zamarashkin conjecture on square-submatrix inverse norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging
**Importance:** interesting to the community
**Status:** Partially resolved
**Last checked:** 2026-12-18

**Rating rationale:** Improving the classical bound is challenging and would sharpen stability guarantees for skeleton/CUR approximation.

## Problem statement

For integers $`1\le r< n`$, let $`U\in\mathbb R^{n\times r}`$ satisfy $`U^TU=I_r`$.
Write $`U_I=U(I,:)`$ for $`I\subseteq\{1,\ldots,n\}`$ with $`|I|=r`$, and let $`\|\cdot\|_2`$ denote the spectral norm.

**Conjecture** (Goreinov–Tyrtyshnikov–Zamarashkin [1, Eq. (2.6)]).
Every such $`U`$ admits a nonsingular square submatrix $`U_I`$ satisfying

```math
\|U_I^{-1}\|_2\le\sqrt n.
```

In the notation of [1], this is $`t(r,n)\le\sqrt n`$, where

```math
t(r,n)=
\max_{\substack{U\in\mathbb R^{n\times r}\\U^TU=I_r}}
\qquad
\min_{\substack{I\subseteq\{1,\ldots,n\}\\|I|=r,\ \det(U_I)\ne0}}
\|U_I^{-1}\|_2.
```

The minimum is over nonsingular submatrices; at least one exists because $`\mathop{\mathrm{rank}}\nolimits(U)=r`$.

## Known bounds and cases

The bound

```math
t(r,n)\le\sqrt{r(n-r)+1}
```

is well known and follows from various arguments: maximal volume [1], Bischof–Stewart QR (BSQR) [2, 3], or volume sampling [4, 5] just to name a few.
Also, $`t(r,n)\ge\sqrt n`$ whenever $`r+1`$ divides $`n`$ [1, Lem. 2.2], so the conjectured constant is sharp.

The real case $`r=1`$ is elementary.
Nesterenko [6] proved the real case $`n=4`$, $`r=2`$; Sengupta–Pautov [7] subsequently proved $`r=2`$ for all $`n`$.
Orthogonal completion gives $`t(r,n)=t(n-r,n)`$. Together with the rank-three results below, this settles the real conjecture for every $`n\le 7`$ [10, Table 2].
These inverse norms control pseudoskeleton approximation errors [1, Thms. 3.1–3.2].

## Literature update — 2026-11-29

Bonan Sun strengthens the real two-column result to positive weights
$`w_1,\ldots,w_n`$ with $`\sum_i w_i\le 1`$. Theorem 1.1 gives a nonsingular
row pair $`I=\{i,j\}`$ such that

```math
\bigl\|U_I^{-1}\mathop{\mathrm{diag}}\nolimits(\sqrt{w_i},\sqrt{w_j})\bigr\|_2\le 1.
```

Choosing $`w_i=1/n`$ recovers the $`\sqrt n`$ inverse norm bound. The
row-elimination construction in Section 3 finds a qualifying pair in one
pass with $`O(n)`$ arithmetic operations by retaining at most three weighted
rows after each step.
[Preprint, Theorem 1.1 and Section 3](https://arxiv.org/html/2611.34506v1).

On the explicit family in Proposition 4.2, global maximum-volume
selection, local maximum-volume swaps under the stated initialization or
swap tolerance, pivoted QR, Bischof–Stewart QR and partial-pivoted LU all
return pairs with inverse norm exceeding $`\sqrt n`$. The real existence
question for $`3\le r\le n-3`$ was open at the time.
[Preprint, Proposition 4.2](https://arxiv.org/html/2611.34506v1).

## Computer-assisted partial result for the real (6,3) case — 16 December 2026

Nazeeh Abdul-Hadi proves that every real $`6\times3`$ matrix $`U`$ with $`U^TU=I_3`$ has a row submatrix $`U_I`$ with $`\|U_I^{-1}\|_2\le\sqrt6`$. The paper classifies the four equality classes. [Pinned preprint](https://github.com/nazeeh111/open-mathematics/blob/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/31-real-gtz/paper.pdf).

The catalog review checked the reduction and replayed the rational estimates, equality examples, and both integer interval implementations. Both traversals reproduced the reported counts. In Lean, the universal implication assumes `0 < GTZ.Grid.check 121`. The weighted case and the unrestricted real conjecture remain open.
[Review](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/452#issuecomment-7782814891) · [Certificate and replay record](https://github.com/nazeeh111/open-mathematics/blob/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/31-real-gtz/verification.md) · [Lean statement](https://github.com/nazeeh111/open-mathematics/blob/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/31-real-gtz/lean/GTZ/Result.lean).

## Computer-assisted real cases through seven rows — 16 December 2026

Acevedo, Blekherman, Debus, Lee and Riener [10, §3.3] give an independent
proof for $`(6,3)`$ and prove the real $`(7,3)`$ case. Their preprint
selects columns of $`A=U^T`$. For $`n=6,7`$, [Theorem 3.30](https://arxiv.org/html/2612.26932v1#S3.Thmtheorem30)
and [Theorem 3.31](https://arxiv.org/html/2612.26932v1#S3.Thmtheorem31),
respectively, give three columns with $`\sigma_{\min}(A_I)\ge 1/\sqrt n`$.
Since $`A_I=U_I^T`$, this is exactly $`\|U_I^{-1}\|_2\le\sqrt n`$.
The attaining examples and orthogonal completion give

```math
t(3,6)=\sqrt6,\qquad t(3,7)=t(4,7)=\sqrt7.
```

The [six-row proof](https://github.com/TheNitromeFan/locally-psd-gtz/blob/065e017a9a60d014944aa1e666433e8ea3f7dff6/gtz/6-3/proof.pdf),
dated 30 November 2026, reduces the problem to 194 symmetry classes.
The [certificates](https://github.com/TheNitromeFan/locally-psd-gtz/tree/065e017a9a60d014944aa1e666433e8ea3f7dff6/gtz/6-3/verification)
exclude 192 classes by linear inequalities in squared Plücker coordinates
and the last two by polynomial identities of degrees six and ten. The [seven-row proof and certificates](https://github.com/TheNitromeFan/locally-psd-gtz/tree/065e017a9a60d014944aa1e666433e8ea3f7dff6/gtz/7-3)
exclude 602 of 604 classes by linear and polynomial certificates.
Interval subdivision, local estimates and signed Plücker coordinates
exclude the last two families. The [verification programs](https://github.com/TheNitromeFan/locally-psd-gtz/tree/065e017a9a60d014944aa1e666433e8ea3f7dff6#running-the-verifiers)
check the proposed certificates with exact arithmetic. The authors'
[seven-row replay record](https://github.com/TheNitromeFan/locally-psd-gtz/blob/065e017a9a60d014944aa1e666433e8ea3f7dff6/gtz/7-3/verification/records/replay.json)
covers all three charts.

## Proposed complex extension (retained statement; refuted below)

Define $`t_{\mathbb C}(r,n)`$ analogously using $`U\in\mathbb C^{n\times r}`$ with $`U^*U=I_r`$, where $`*`$ denotes conjugate transpose.
The minimization again runs only over nonsingular $`U_I`$.
The classical bound $`\sqrt{r(n-r)+1}`$ also holds over $`\mathbb C`$ [3].

**Conjecture (proposed by the contributor).** There is an absolute constant $`\alpha`$, independent of $`r`$ and $`n`$, such that

```math
t_{\mathbb C}(r,n)\le\alpha\sqrt n,
\qquad 1\le r< n.
```

The proposed dimension-independent bound is refuted by the submission below. The optimal dimension-dependent growth remains undetermined.
The constant $`\alpha=1`$ fails: $`t_{\mathbb C}(2,4)=\sqrt{3+\sqrt3}>2`$ [8, 9].
For two columns, Nesterenko [9, Prop. 1] proves

```math
t_{\mathbb C}(2,n)\le c_2\sqrt n,
\qquad c_2=\left(2-\frac2{\sqrt3}\right)^{-1/2}\approx1.08766,
```

with equality whenever $`4\mid n`$, which already ruled out $`\alpha< c_2`$; the new result rules out every finite universal $`\alpha`$.

## Partial resolution — 13 September 2026

**Author:** Sidney Holden, Center for Computational Biology, Flatiron Institute, Simons Foundation ([verified affiliation and provenance](../../references/holden-ra18-2026-09-13/SUBMISSION.md)).

**The separate complex extension is resolved negatively; the original real conjecture remains open.** [Theorem 2.1 and Section 3 of the manuscript](../../references/holden-ra18-2026-09-13/manuscript/ra18.pdf) give an explicit recursive family. Set

```math
\omega=e^{2\pi i/3},\qquad
 a=\frac{(1,1,1)^T}{\sqrt3},\qquad
 c=\frac{(1,\omega,\omega^2)^T}{\sqrt3},\qquad
 U_0=\frac{(1,1)^T}{\sqrt2},
```

and define

```math
U_{k+1}=[\,U_k\otimes a\quad I_{2\cdot3^k}\otimes c\,].
```

Then $`U_k\in\mathbb C^{(2\cdot3^k)\times3^k}`$ has orthonormal columns and every row has squared norm $`1/2`$. Every nonsingular square row submatrix obeys

```math
\|U_{k,I}^{-1}\|_2^2\ge\frac{3\cdot4^k+1}{2},
\qquad
\frac{t_{\mathbb C}(3^k,2\cdot3^k)}{\sqrt{2\cdot3^k}}
\ge\sqrt{\frac{3\cdot4^k+1}{4\cdot3^k}}\longrightarrow\infty.
```

The proof classifies every nonsingular lifted selection and proves the squared-inverse-norm recurrence $`b(U_{k+1})\ge4b(U_k)-3/2`$; it does not infer a universal claim from sampled matrices. Sections 5–6 additionally give exact spectra and basis counts and the all-dimensions lower bound

```math
t_{\mathbb C}(r,n)\ge\sqrt{\frac3{32}}\,\sqrt n\,
\min(r,n-r)^{\log_3 2-1/2}.
```

For real matrices, Theorem 7.2 proves the original $`\sqrt n`$ bound when the nonzero rows occupy at most $`r+2`$ one-dimensional subspaces, with arbitrary lengths and multiplicities. Its weighted-complement argument uses the real two-column theorem [7]. Section 8 supplies sharp real examples for every $`1\le r< n`$; this is a lower bound, not a proof of the conjectured upper bound for arbitrary real frames.

The [independent Codex AI-agent audit](../../references/holden-ra18-2026-09-13/independent-review.md) passed these stated scopes and records the reproducibility checks and their limits. This is informal automated review, not external human peer review or formal verification. No Lean verification was performed, and no priority claim is asserted. [Manuscript source](../../references/holden-ra18-2026-09-13/manuscript/ra18.tex) · [Code, results and submission record](../../references/holden-ra18-2026-09-13/README.md).

**Remaining target:** the unrestricted real conjecture for $`n\ge 8`$ and $`3\le r\le n-3`$ outside the proved structured class. Realifying the complex construction does not settle it. RA-18 retains **Partially resolved**, its original ID and statement, and its place in the open count. The optimal complex growth rate also remains undetermined.

## References

1. S. A. Goreinov, E. E. Tyrtyshnikov, and N. L. Zamarashkin, *A theory of pseudoskeleton approximations*, Linear Algebra and its Applications **261** (1997), 1–21.
   [Published paper](https://doi.org/10.1016/S0024-3795(96)00301-1).
2. A. Damle, *Computing Strong Rank-Revealing Factorizations for Matrices with Orthonormal Rows*, arXiv: 2607.13532v1 (2026).
   [Preprint](https://arxiv.org/pdf/2607.13532v1).
3. A. I. Osinsky, *Close to optimal column approximation using a single SVD*, Linear Algebra and its Applications **725** (2025), 359–377.
   [Published paper](https://doi.org/10.1016/j.laa.2025.07.016).
4. H. Avron and C. Boutsidis, *Faster subset selection for matrices and applications*, SIAM Journal on Matrix Analysis and Applications **34** (2013), 1464–1499.
   [Published paper](https://doi.org/10.1137/120867287).
5. A. Cortinovis and D. Kressner, *Adaptive Randomized Pivoting for Column Subset Selection, DEIM, and Low-Rank Approximation*, SIAM Journal on Matrix Analysis and Applications **47** (2026), 25–47.
   [Published paper](https://doi.org/10.1137/24M1719189).
6. Y. Nesterenko, *Submatrices with the best-bounded inverses: revisiting the hypothesis*, arXiv: 2303.07492 (2023; revised 2024).
   [Preprint](https://arxiv.org/abs/2303.07492).
7. R. Sengupta and M. Pautov, *On the submatrices with the best-bounded inverses*, arXiv: 2604.05944v5 (2026).
   [Preprint](https://arxiv.org/html/2604.05944v5).
8. Y. Nesterenko, *Submatrices with the best-bounded inverses: Studying $`\mathbb R^{n\times2}`$ and* $`\mathbb C^{n\times2}`$, arXiv: 2408.16631v1 (2024).
   [Preprint](https://arxiv.org/html/2408.16631v1).
9. Y. Nesterenko, *Submatrices with the best-bounded inverses: an asymptotically tight upper bound for* $`\mathbb C^{n\times2}`$, arXiv: 2604.24087v1 (2026).
   [Preprint](https://arxiv.org/html/2604.24087v1).
10. J. Acevedo, G. Blekherman, S. Debus, S. Lee, and C. Riener, *Eigenvalues of locally positive semidefinite matrices: Frames, Grassmannians, Graphs, and the GTZ Conjecture*, arXiv:2612.26932v1 (2026).
    [Preprint](https://arxiv.org/abs/2612.26932v1) · [Section 3.3](https://arxiv.org/html/2612.26932v1#S3.SS3) · [Table 2](https://arxiv.org/html/2612.26932v1#S3.T2).

## Earlier literature status check — 2026-09-11

The earlier check of [1]–[9] and later-resolution searches found no general real-case resolution or resolution of the proposed complex extension. The latter finding is superseded by the independently audited submission above.
The real two-column result is a preprint and supports the partially resolved status.

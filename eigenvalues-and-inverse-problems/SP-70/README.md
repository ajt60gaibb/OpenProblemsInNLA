# SP-70 — How many characteristic polynomials fit in an integer box?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2026-12-30

**Rating rationale:** Counting coefficient vectors overestimates the possibilities unless one can realize them by small integer matrices. The exponent would quantify the diversity of exact spectral data under a height bound.

## Problem statement

For fixed $`n`$, determine the sharp exponent in $`H`$ of the number of distinct characteristic polynomials of integer matrices with $`\max_{ij}|a_{ij}|\le H`$ as $`H\to\infty`$. In particular, is the coefficient-counting exponent $`n(n+1)/2`$ attainable?

## Relevance

The number of possible spectra bounds the information needed to encode exact spectral output.

## References and status check

Abrams et al. (2022), §6, question 2. [*On Eigenvalue Gaps of Integer Matrices*](https://arxiv.org/abs/2212.07032).

**Editorial formulation.** The 2025 revision [arXiv 2310.09052](https://arxiv.org/abs/2310.09052) improves lower bounds using irreducible characteristic polynomials. Counting matrices with irreducible polynomials is a different statistic.

## Solution claim — 2026-12-30

Luca Blanchi's December preprint, Theorem 1 and the paragraph following
it, claim that for every fixed $`n`$ and $`\varepsilon>0`$, at most
$`O_{n,\varepsilon}(H^{n(n-1)/2+\varepsilon})`$ integer matrices in the
box with entry bound $`H`$ can share any one characteristic
polynomial. The bound is uniform over the polynomial.
[Preprint, Theorem 1](https://hexagonmath.org/pdf/2612.02606v1).

The box contains $`(2\lfloor H\rfloor+1)^{n^2}`$ matrices. Dividing this
count by the claimed multiplicity bound gives at least
$`\Omega_{n,\varepsilon}(H^{n(n+1)/2-\varepsilon})`$ distinct characteristic
polynomials. The coefficient of $`x^{n-j}`$ is a signed sum of principal
$`j\times j`$ minors and has magnitude $`O_n(H^j)`$. Counting the possible
integer coefficients gives the upper bound $`O_n(H^{n(n+1)/2})`$.
Together these yield the proposed sharp exponent $`n(n+1)/2`$, subject
to the claimed uniform bound. The proof of that bound awaits independent
review.

## Counting distinct characteristic polynomials by successive bands

A direct construction proposes the stronger count $`\Theta_n(H^{n(n+1)/2})`$ without using the uniform multiplicity claim. Take a prime $`H/2< q\le H`$ for sufficiently large $`H`$. Use upper Hessenberg matrices with subdiagonal $`q`$, strictly increasing diagonal $`0\le d_1<\cdots< d_n< q`$ and arbitrary entries in $`\{0,\ldots,q-1\}`$ above it. The characteristic polynomial modulo $`q`$ recovers the diagonal from its ordered residues.

Suppose two matrices in this family have the same polynomial and agree through superdiagonal $`k-1`$. A permutation term using a jump of at least $`k`$ columns to the right requires at least $`k`$ subdiagonal steps. At exactly $`k`$ steps it consists of one jump of length $`k`$, the consecutive return steps and fixed points. Subtracting the two characteristic polynomials, dividing by $`q^k`$ and reducing modulo $`q`$ thus gives

```math
\sum_{i=1}^{n-k}(a_{i,i+k}-a'_{i,i+k})
\prod_{j\notin[i,i+k]}(x-d_j)=0\quad\text{in }\mathbb F_q[x].
```

At $`x=d_\ell`$ the product vanishes for $`i>\ell`$ and is nonzero for $`i=\ell`$. Triangular substitution recovers the entire band. Induction gives $`\binom qn q^{n(n-1)/2}`$ distinct polynomials, matching the coefficient upper bound in order.

The same construction allows irreducibility and positive simple roots. For $`n\ge2`$ put $`L=q/(n+1)`$ and $`\tau=1/(16(n+1))`$. Take even diagonals within $`L/8`$ of $`iL`$ and even upper entries at most $`q\tau^n/(16n(n+1))`$, with $`a_{1n}\equiv2\pmod4`$. Each variable still has $`\Omega_n(q)`$ choices. Modulo two the polynomial is $`x^n`$, and only the full cycle contributes to the constant term modulo four, giving $`2`$. Eisenstein applies. For $`D=\mathrm{diag}(1,\tau^{-1},\ldots,\tau^{1-n})`$, the off-diagonal row sums of $`D^{-1}AD`$ in absolute value are at most $`L/8`$. Disjoint Gershgorin disks each contain one eigenvalue, real by conjugation symmetry and positive by the choice of centers.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-70 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

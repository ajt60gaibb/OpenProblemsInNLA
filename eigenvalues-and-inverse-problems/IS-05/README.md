# IS-05 — The optimal decay exponent for the conditioning of sign matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-17  

**Rating rationale:** Extreme reflects a sharp asymptotic rate tied to longstanding gaps in Hadamard constructions; community impact is a quantitative limit on nearly orthogonal sign matrices.

## Partial bound — 2026-09-11

**Partial bound by Matthew J. Colbrook**, Department of Applied Mathematics and Theoretical Physics, University of Cambridge. [Complete manuscript](solution.md) · [PDF](solution.pdf) · [LaTeX](solution.tex). **Theorems 1–2 and equations (4)–(8).**

The odd-order obstruction proves $`\alpha_*\le1/2`$ by an all-orders Gram-matrix variance argument. Theorem 2 also strengthens the condition-number lower bound for $`n\equiv2\pmod4`$. Combined with the previously recorded construction bound, the interval is $`17/92\le\alpha_*\le1/2`$. The exact value of $`\alpha_*`$ and a matching exponent construction remain open; this entry continues to count as open.

The complete argument received an independent Codex-agent **PASS** (partial result only) on 11 September 2026. The [review report](../../references/colbrook-additional-2026-09-11/verification/reviews/IS-05-review.md) records the exact scope and a hash of the original reviewed manuscript. The mathematical sections remain unchanged in the authored version. Original ChatGPT generation is disclosed; no external human peer review or formal proof certificate is asserted. [Submission and verification record](../../references/colbrook-additional-2026-09-11/README.md).

The difficulty and importance ratings still apply to the surviving exact-exponent question.

The review also checked [Alexeev–Jasper–Mixon, version 2](https://arxiv.org/html/2511.14653v2), dated 18 August 2026, §5, Problem 11; it retains the earlier construction exponent and obstruction.

## Context and notation

For $`n\geq1`$, define

```math
h(n)=\min_{A\in\{-1,1\}^{n\times n}}\kappa_2(A),\qquad
\kappa_2(A)=\frac{\sigma_{\max}(A)}{\sigma_{\min}(A)},
```

with $`\kappa_2(A)=+\infty`$ for singular $`A`$.

## Problem statement

Determine the exact number

```math
\alpha_*=\sup\{\alpha\geq0:\ \exists C>0\ \forall n\geq1,
\ h(n)-1\leq Cn^{-\alpha}\}.
```

The constant $`C`$ may depend on $`\alpha`$, but not on dimension. This
specifies the uniform asymptotic power exponent; logarithmic factors do not
change the supremum. Orders admitting exact Hadamard matrices have
$`h(n)-1=0`$, which are included without taking logarithms of zero.
Before the 2026-09-11 update above, the recorded bounds were $`17/92\leq\alpha_*\leq1`$.

## References

Alexeev, Jasper, and Mixon,
[*Asymptotically optimal approximate Hadamard matrices*](https://arxiv.org/html/2511.14653v1),
§6, Problem 11; the supremum above is an editorial precise formulation of
its decay-exponent question. Steinerberger,
[*Open Problems*](https://faculty.washington.edu/steinerb/openproblems.pdf),
Problem 69, November 2025 update, identifies the sharp rate as unresolved.

## Improved lower bound on the exponent — 2026-11-27

Joshua Mark's [paper at the registered revision](https://github.com/L-iet/HadamardTensorStability/blob/847ccb97f60d099ae05215df7ff8c003f482783a/paper/main.pdf),
Theorems 13.2–13.3, gives constants $`E>0`$ and $`N`$ such that

```math
h(n)-1\le n^{-1/4}\exp\!\left(E\frac{\log n}{\log\log n}\right)
\qquad(n\ge N).
```

The proof uses the subpolynomial gap to a Hadamard order, repairs a
submatrix to obtain an almost flat orthogonal matrix, and rounds to
signs with an operator-norm error bound. The study and its Lean
development are [registered with Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000016&version=1).

For every $`\alpha<1/4`$, the exponential factor is at most
$`n^{1/4-\alpha}`$ eventually. A larger constant covers the finitely
many small orders, since nonsingular sign matrices exist at every
order. For $`n\ge3`$ one example is $`\mathbf1\mathbf1^T-2I_n`$,
and orders one and two admit Hadamard matrices. Thus the uniform
definition in this entry gives $`1/4\le\alpha_*\le1/2`$, using
Colbrook's upper bound. The exact exponent remains open.

## Logarithmic loss at exponent one quarter — 2026-12-07

Yuhui Zhang's [3 December preprint](https://github.com/Sun-setSilhouette/sign-matrix-asymptotics/blob/89d7a44193f9849866cd91700de4c04e1998fb82/Draft.pdf)
gives $`h(n)-1=O(n^{-1/4}\log n)`$ for all sufficiently large orders.
The structured Hadamard construction retains signed permutation blocks
under Walsh conjugation. Aligned dyadic blocks then give a uniform
variance bound for the independent rounding step. The manuscript's
padding, orthogonal repair and variance estimates passed an independent
informal review. [Author's detailed estimates](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/426#issuecomment-7430760453).

This improves the factor in Mark's estimate recorded above. The bounds
$`1/4\le\alpha_*\le1/2`$ still leave the exact exponent open.

## Logarithm-free rate at exponent one quarter — 10 December 2026

Theorem 1 of Yuhui Zhang's [revised preprint](https://github.com/Sun-setSilhouette/sign-matrix-asymptotics/blob/712f11eb9eff6c2d2144c1d260dd618a8d32bda6/Logarithm-Free-Asymptotics.pdf)
proves, through all positive integer orders,

```math
\limsup_{n\to\infty} n^{1/4}\bigl(h(n)-1\bigr)\le8\sqrt{3}.
```

The construction uses two Hadamard orders and a rectangular sign border.
Control of both the row and column variance sums allows the
Marcus–Spielman–Srivastava interlacing bound to give the stated constant.
An independent informal Codex review checked the size choice, rectangular
border estimates and both variance bounds.
[Author's submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/426#issuecomment-7593423917) ·
[Review](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/426#issuecomment-7782810477).

This attains the uniform rate $`h(n)-1=O(n^{-1/4})`$.
The exact exponent remains open in $`[1/4,1/2]`$.

## Earlier status check — 2026-09-08

Searches for `approximate Hadamard 17/92 2026` and
`approximate Hadamard condition 2026 sharp` found no exact exponent. A global
constant as in [IS-04](../IS-04/README.md) does not specify a decay exponent, while an asymptotic
exponent permits finitely many exceptions to any proposed sharp constant.
The two independently posed problems are therefore retained separately.

## Audit update — 2026-09-10

Rechecked [Alexeev–Jasper–Mixon](https://arxiv.org/html/2511.14653v1), §6, Problem 11, and [Steinerberger's problem collection](https://faculty.washington.edu/steinerb/openproblems.pdf), Problem 69. Both leave the sharp rate unresolved. Searches for later approximate-Hadamard conditioning exponents found no determination of the optimum; a nonsharp exponent bound does not by itself resolve the target.

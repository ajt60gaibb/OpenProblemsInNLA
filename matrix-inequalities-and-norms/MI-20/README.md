# MI-20 — Sharp subquadratic Lee constants for sums of matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Lean verified  
**Last checked:** 2026-12-29

**Rating rationale:** Determining a sharp two-parameter function after the proposed formula failed is challenging; matrix-sum bounds affect norm estimates used across NLA.

## Lean proof and verification evidence — 2026-12-29

**Exact resolution.** Marcio Díaz gives an absolutely convergent
series for the sharp constant for every integer $`m\ge2`$ and real
$`1< p<2`$. In terms of the prescribed finite power means $`T_j`$
over rational-entry matrices, the answer is

```math
C_p(m)=T_0+\sum_{j=0}^{\infty}(T_{j+1}-T_j),
\qquad
0\le C_p(m)-T_j\le 3/2^{j+2}.
```

Here each $`T_j`$ is specified by $`m,p,j`$. The certified error
makes this an exact formula with an explicit truncation rule. The
prescribed matrix orders are too large for practical evaluation.
[Preprint, §1.1 and §9](../../references/mi20-effective-series-2026-12-12/MI20-Whitepaper.pdf).

The declarations `Lee.solution` and `CheckMI20.check` identify this
value with the supremum over every positive matrix order and the
catalog's exact quotient. They use complex square matrices, the
positive square root of $`A^*A`$, and the unnormalized Schatten norm.
The theorem includes leastness of the coefficient, absolute
summability and the one-sided error bound.
[Pinned proof](https://github.com/spaceresearchai/OpenProblemsInNLA/blob/d35024e4b65b46294749c8af1295e0869a22bb18/references/mi20-effective-series-2026-12-12/lean/Lee.lean) ·
[Direct statement check](https://github.com/spaceresearchai/OpenProblemsInNLA/blob/d35024e4b65b46294749c8af1295e0869a22bb18/references/mi20-effective-series-2026-12-12/lean/StatementCheck.lean) ·
[Norm definitions](https://github.com/spaceresearchai/OpenProblemsInNLA/blob/d35024e4b65b46294749c8af1295e0869a22bb18/references/mi20-effective-series-2026-12-12/lean/NLA/MI20/Definitions.lean).

The 12 December build log checks both declarations under Lean 4.36.0.
The Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The axiom audit lists `propext`, `Classical.choice` and `Quot.sound`. The extended replay
covers `Lee.solution`, and the direct statement was checked separately.
The catalog reviewed the source, logs and statement correspondence.
In the pinned project run `lake exe cache get`,
`bash verify.sh --extended` and `lake env lean StatementCheck.lean`.
[Reproduction and dated logs](../../references/mi20-effective-series-2026-12-12/verification/README.md).

## Lean 4 formalization — finite-matrix Hadamard Three-Lines bounds and self-adjoint barrier

**Author:** Marcio Diaz (Space AI). [Pinned Lean 4.33.1 + Mathlib project](lean/README.md) · [Target signatures (`Challenge.lean`)](lean/Challenge.lean) · [Proof exports (`Solution.lean`)](lean/Solution.lean) · [Comparator config](lean/comparator.json) · [Metadata manifest](lean/formalization.yaml).

The pinned project [`matrix-inequalities-and-norms/MI-20/lean`](lean/) mechanizes 15 finite-matrix theorems on finite square matrices over the complex numbers in Lean 4.33.1 + Mathlib with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only, as checked by the [isolated Linux Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/46837531463/job/143309806276). Specifically, starting from raw complex matrices, it proves:

1. **Modulus characterization, polar decomposition, and Schatten Hölder:** $`|A| \succeq 0`$, $`|A|^2 = A^* A`$, uniqueness of the PSD square root, $`\|A\|_1 = \mathop{\mathrm{Re}}\nolimits(\mathop{\mathrm{tr}}\nolimits|A|)`$, $`\|A\|_2^2 = \mathop{\mathrm{Re}}\nolimits(\mathop{\mathrm{tr}}\nolimits(A^* A))`$, polar decomposition $`A = U|A|`$, and $`|\mathop{\mathrm{tr}}\nolimits(X Y)| \le \|X\|_q \|Y\|_p`$.
2. **Endpoint bounds ($`p = 1`$ and sharp $`p = 2`$):** The $`p = 1`$ triangle inequality $`\|\sum_k A_k\|_1 \le \|\sum_k |A_k|\|_1`$, the $`p = 2`$ summand-count and matrix-order bounds $`\sqrt{(1 + \sqrt{m})/2}`$ and $`\sqrt{(1 + \sqrt{n})/2}`$, and their combined sharp form $`\|\sum_k A_k\|_2 \le \sqrt{(1 + \sqrt{\min(m, n)})/2}\,\|\sum_k |A_k|\|_2`$.
3. **Hadamard Three-Lines log-convexity and finite-matrix interpolation bounds ($`1 < p < 2`$):** Log-convexity of $`1/p \mapsto \ln c_p(m, n)`$ for all $`1 \le p_0 < p < p_1 < \infty`$, yielding for every $`n \ge 1`$, $`m \ge 1`$, and $`1 < p < 2`$:

```math
\left\|\sum_{k=1}^m A_k\right\|_p
\le \left(\frac{1 + \sqrt{\min(m, n)}}{2}\right)^{1 - 1/p} \left\|\sum_{k=1}^m |A_k|\right\|_p
\le \left(\frac{1 + \sqrt{m}}{2}\right)^{1 - 1/p} \left\|\sum_{k=1}^m |A_k|\right\|_p.
```

4. **Finite-matrix self-adjoint barrier ($`p \ge 1`$):** Every Hermitian tuple $`A_1, \dots, A_m \in \mathbb{C}^{n\times n}`$ satisfies $`\|\sum_k A_k\|_p \le \|\sum_k |A_k|\|_p`$.

**Attribution and scope:** The finite-matrix complex-interpolation convexity in $`1/p`$ and the resulting bounds above were proved earlier in the [Evidence Press candidate (Version 0.1.0-candidate, 15 November 2026, DOI 10.5281/zenodo.24237738, Theorem 2.3, Corollary 2.4, and Section 7)](https://github.com/ipitchford/schatten-sum-of-moduli-constants/blob/v0.1.0-candidate/manuscript.tex), citing Lin–Zhang, Tang–Zhang, and Zhang (Theorem 6.2) for the $`p = 2`$ endpoint constants. These 15 declarations give finite-matrix bounds and leave the exact dimension-independent constant open in that work.

## Partial resolution — a prescribed sum of moduli

Fix $`1< p<2`$ and a nonzero positive semidefinite matrix $`B`$.
Write $`q=p/(2-p)`$. For matrices satisfying $`\sum_j |A_j|=B`$,
the following bound is attained for every $`B`$ when
$`m\ge\mathop{\mathrm{rank}}\nolimits(B)`$:

```math
\left\|\sum_{j=1}^m A_j\right\|_p
\le (\mathop{\mathrm{tr}}\nolimits B)^{1/2}
    (\mathop{\mathrm{tr}}\nolimits B^q)^{1/(2q)}.
```

This gives an exact fixed-dimension constant when $`m\ge n`$.
For two summands the bound is attained precisely when the nonzero
eigenvalues of

```math
H=B-\frac{\mathop{\mathrm{tr}}\nolimits B}{\mathop{\mathrm{tr}}\nolimits B^q}\,B^q
```

come in opposite pairs, including multiplicities. This criterion
also applies to prescribed sums of moduli of arbitrarily large rank.
The dimension-independent constant $`C_p(m)`$ still requires controlling
unrestricted $`B`$ of rank greater than $`m`$.

The [Evidence Press candidate, Theorem 2.1 and Lemma 5.1](https://github.com/ipitchford/schatten-sum-of-moduli-constants/blob/v0.1.0-candidate/manuscript.tex)
gives the spectral bound, its rectangular Hölder equality condition,
and the exact constant when $`m\ge n`$. The argument below uses
that condition to test attainability for each prescribed $`B`$.
The source credits Pang's extremal construction and Zhang's
Frobenius argument.

### Equality for a prescribed spectrum

Set $`P_j=|A_j|`$ and write $`A_j=U_jP_j`$ by polar decomposition,
extending each polar factor to a unitary. Form the block rows
$`X=[U_jP_j^{1/2}]_{j=1}^m`$ and $`Y=[P_j^{1/2}]_{j=1}^m`$.
Then $`XY^*=\sum_j A_j`$, $`YY^*=B`$, and
$`\|X\|_2^2=\mathop{\mathrm{tr}}\nolimits B`$. Schatten Hölder with exponents
$`2,2q`$ gives the bound.

Put $`k=(\mathop{\mathrm{tr}}\nolimits B/\mathop{\mathrm{tr}}\nolimits B^q)^{1/2}`$.
Equality forces $`X=kWB^{(q-1)/2}Y`$ for an isometry $`W`$
on the support of $`B`$. To see the equality requirement, take a
dual maximizer $`Z`$ with $`\|Z\|_{p'}=1`$,
$`p'=p/(p-1)`$. The Hölder proof bounds
$`|\mathop{\mathrm{tr}}\nolimits(ZY)^*X|`$ by $`\|X\|_2\|ZY\|_2`$, then
bounds $`\|ZY\|_2^2=\mathop{\mathrm{tr}}\nolimits(Z^*Z B)`$ by
$`\|Z^*Z\|_{p'/2}\|B\|_q`$. Equality in positive trace Hölder
gives $`Z^*Z`$ proportional to $`B^{q-1}`$. Equality in
Hilbert–Schmidt Cauchy–Schwarz makes $`X`$ proportional to
$`ZY`$. The Frobenius norm of $`X`$ fixes $`k`$, with the
phase absorbed into $`W`$.

Work on the support of $`B`$ and define
$`E_j=B^{-1/2}P_j B^{-1/2}`$. The equality requirement gives
$`A_j=kWB^{(q-1)/2}P_j`$. Comparing $`A_j^*A_j`$ with $`P_j^2`$
therefore yields

```math
E_jHE_j=0,\qquad E_j\succeq0,\qquad \sum_j E_j=I.
```

Conversely, any such $`E_j`$ yield
$`A_j=kB^{q/2}E_jB^{1/2}`$. Directly,
$`A_j^*A_j=(B^{1/2}E_jB^{1/2})^2`$, so their moduli sum to
$`B`$. Their sum is $`kB^{(q+1)/2}`$, which attains the bound
because $`p(q+1)/2=q`$. This proves the criterion.

The matrix $`H`$ is traceless. Any traceless Hermitian matrix
has an orthonormal basis on which its quadratic form has zero
diagonal. Choose a unit vector of quadratic form zero by taking a
linear combination of eigenvectors with opposite eigenvalue signs
unless the matrix is zero. Its orthogonal compression is again
traceless, so induction constructs the basis. The rank-one
projections on these vectors satisfy the criterion. Extra summands
can be zero. Maximizing the resulting exact expression over the
eigenvalues $`\lambda_i\ge0`$ of $`B`$ gives the fixed-order
constant for $`m\ge n`$:

```math
\max_{\substack{\lambda_i\ge0\\\sum_i\lambda_i=1}}
\frac{(\sum_i\lambda_i^q)^{1/(2q)}}{(\sum_i\lambda_i^p)^{1/p}}.
```

The source's Lemma 3.1 further reduces this maximum to a single
eigenvalue ratio. The construction also gives this constant for
the class $`\mathop{\mathrm{rank}}\nolimits(B)\le m`$ in arbitrary ambient
dimensions, with $`n=m`$ in the displayed scalar problem.

For two summands write $`E=E_1`$ and $`E_2=I-E`$. The form of
$`H`$ vanishes between any two vectors in the range of either
effect. Any vector in both ranges is in the kernel of $`H`$,
since the two ranges together span the support of $`B`$.
In particular the eigenspaces of $`E`$ for eigenvalues in $`(0,1)`$
lie in that kernel. On the remaining orthogonal sum of the
$`0`$ and $`1`$ eigenspaces, both diagonal blocks of $`H`$ vanish.
Changing the sign of one of these blocks' subspaces conjugates
$`H`$ to $`-H`$, so the spectrum has the claimed symmetry.
Conversely, pair orthonormal eigenvectors $`u,v`$ of $`H`$ for
opposite nonzero eigenvalues. The vectors $`(u+v)/\sqrt2`$ span
one subspace on which the form vanishes and $`(u-v)/\sqrt2`$ span
its orthogonal counterpart. Assign the kernel to either subspace.
Their projections are the two required effects. In the nonsymmetric
case the bound is strict because the set of tuples with fixed modulus
sum is closed and bounded in finite dimensions.

The same criterion gives an exact summand threshold when $`H`$ has
only one positive or only one negative eigenvalue. Compress all the
effects to the support of $`H`$, of dimension $`d=\mathop{\mathrm{rank}}\nolimits(H)`$.
Their ranges still carry the zero form of $`H`$. A subspace on which
this form vanishes projects injectively to each of the positive and
negative eigenspaces, so each compressed effect has rank at most one
under the stated hypothesis. They sum to identity there, giving
$`m\ge d`$. Conversely a neutral orthonormal basis on that support
gives $`d`$ effects, with the kernel of $`H`$ assigned to one of them.
Thus the spectral bound is attained exactly when $`m\ge d`$ in this
case.

## Structural non-attainment and exact 2×2 collapse — 27 November 2026

**Author:** Marcio Diaz (Space AI). [Preprint PDF](../../references/diaz-mi20-2026-11-27/mi20_subquadratic_lee_whitepaper.pdf) · [Zenodo DOI 10.5281/zenodo.24591861](https://doi.org/10.5281/zenodo.24591861) · [Submission and reproduction scripts](../../references/diaz-mi20-2026-11-27/README.md).

For every $`1 < p < 2`$ and $`m \ge 2`$, the optimal constants increase
strictly with matrix dimension over both the real and complex fields
(Theorem 1). This confirms the dimensional growth suggested in Qiu's §5.
Corollary 1 transfers the result to concave-function Lee constants using
Xing Li's Theorem 1.1. On an infinite-dimensional separable Hilbert space,
every summand of an attaining tuple would have to have infinite rank
(Theorem 2).

Theorem 3 determines the same $`2\times 2`$ constant over both fields
for every $`p > 1`$ and $`m \ge 2`$. It is independent of the number of
summands and gives $`C_{3/2,m}(2) = ((107 + 51\sqrt{17})/256)^{1/6}`$
and $`C_{4/3,m}(2) \approx 1.0183023754`$. Theorem 4 supplies explicit
integer $`2\times 3`$ witnesses above the $`2\times 2`$ optimum for
$`p \in \{3/2, 4/3, 5/4\}`$, with exact rational certificates.
Proposition 5 gives a rank obstruction for a finite tuple attaining the
dimension-independent constant at $`p \ge 2`$.

The dimension-independent constant $`C_p(m) = C_{p,m}(\infty)`$
is left undetermined by that paper for the full range. The
[audit and reproduction notes](../../references/diaz-mi20-2026-11-27/README.md#audit-notes)
record the scope of the informal review.

## Reviewed continuation — 13 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) supplies the uniform bound $`C_{4/3}(2)\le(861/800)^{1/4}`$ and interpolated two-summand bounds in the [corrected fourth-round report](../../references/holden-continuations-2026-09-13/MI-20/report.pdf), interval certificate and interpolation sections. Exact rational certificates cover a full parameter interval in every matrix order; numerical optimizers are not the proof. The independent review identified and corrected the conjugation in the cyclic-reduction construction before accepting the publication version.

The September report gives different upper and lower bounds. It leaves the exact function for every $`m\ge2`$ and $`1< p<2`$ undetermined. It characterizes the constant by a positive power system.

The [independent informal Codex AI-agent review](../../references/holden-continuations-2026-09-13/verification/MI-20/review.md) records its accepted scope and checks. [Submission, original package, reproduction and verified affiliation](../../references/holden-continuations-2026-09-13/README.md). This is not external human peer review or formal verification; no Lean verification was performed.


## Audited dual and projective reductions — 12 September 2026

**Author:** Sidney Holden, Center for Computational Biology, Flatiron Institute, Simons Foundation. [Submission and verified affiliation](../../references/holden-matrix-2026-09-12/README.md).

[Sections 1–4](../../references/holden-matrix-2026-09-12/MI-20/result.md) give the known positive dual formulation (Qiu, Proposition 3.1), a fixed-dimension binary projection reduction, and an all-summands projective dilation preserving the supremum over dimensions. These lemmas leave the dimension-independent constant undetermined.

A separate [independent Codex AI-agent audit](../../references/holden-matrix-2026-09-12/verification/MI-20-MI-27-review.md) passed this limited scope. This is informal automated review; no complete resolution, historical novelty, external human peer review or formal verification is claimed. No Lean verification was performed.

## Problem statement

For a complex square matrix $`X`$, write $`|X|=(X^*X)^{1/2}`$ and $`\|X\|_p=(\mathop{\mathrm{tr}}\nolimits|X|^p)^{1/p}`$. For every integer $`m\ge2`$ and real $`1< p<2`$, determine exactly the dimension-independent constant

```math
C_p(m)=\sup_{n\ge1}\ \sup_{A_1,\ldots,A_m\in\mathbb C^{n\times n},\,\sum_j|A_j|\ne0}
\frac{\|\sum_{j=1}^m A_j\|_p}{\|\sum_{j=1}^m|A_j|\|_p}.
```

Thus the requested answer is the optimal constant, as a function of both $`p`$ and $`m`$, in the corresponding Schatten norm inequality. An upper bound alone does not settle the problem. All matrix orders are included in the same supremum.

These constants quantify the loss when replacing a matrix sum by the sum of its positive semidefinite moduli, an operation common in norm estimates for matrix computations. This is distinct from constants comparing the arithmetic and symmetric moduli of one matrix (catalog MI-09).

## References

1. X. Li, *Sharp Concave-Function Transfer for Lee-Type Schatten Norm Inequalities*, arXiv:2608.25989v1 (2026), §1, equations defining the linear constants, and §4, Problem 4.2. [Full text](https://arxiv.org/html/2608.25989).
2. Q. Tang and S. Zhang, *Generalizing Lee's conjecture on the sum of absolute values of matrices*, Linear Algebra Appl. 731 (2026), 196–204, original candidate and endpoint results. [Preprint](https://arxiv.org/abs/2510.16846).
3. H. Qiu, *Sharp quasi-reverse Minkowski inequality for Schatten norms* (2026), the two-matrix sharp result for $`p\ge2`$ and counterexamples in the subquadratic interval. [Preprint](https://arxiv.org/abs/2608.17565).

Status check (2026-09-10): Li's current v1, dated August 26, explicitly retains this problem after proving equality of the sharp linear and concave-function constants. Its §4 records failure of the Tang–Zhang candidate throughout $`1< p<2`$. Searches for the exact title, “Lee sharp Schatten constants”, and “Tang Zhang conjecture” with 2025/2026 found no later determination of this entire function. This is a bounded literature check, not a guarantee against an unindexed solution.

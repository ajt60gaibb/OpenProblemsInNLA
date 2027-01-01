# RA-35 — Adaptive product probes without a conditioning bound

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For a real symmetric matrix $`A`$ of order $`q^q`$, suppose each adaptive query returns $`A(v_1\otimes\cdots\otimes v_q)`$ for arbitrary $`v_i\in\mathbb R^q`$. Must a randomized algorithm that estimates $`\|A\|_2`$ within a factor two with probability $`2/3`$ on every input make $`2^{\Omega(q)}`$ queries in the worst case, even without a bound on the condition number of the assembled queries?

**Source.** Meyer, Swartworth & Woodruff (2025), Thm. 6 and §6. [*Understanding the Kronecker Matrix-Vector Complexity of Linear Algebra*](https://arxiv.org/abs/2502.08029).

## Proposed solution

**A uniform bound on query spans.** Write $`N=q^q`$, let $`T`$ be the query budget, and put $`d=Tq^2`$. Assume $`1\le d\le N`$. Let $`S`$ be the unit vectors expressible as sums of $`T`$ product vectors, with arbitrary factors. Their coordinates are polynomials of degree $`q`$ in $`d`$ variables. Every unit vector in every possible query span lies in $`S`$, since scalars can be absorbed into the first factors.

For completeness, $`h`$ polynomials $`f_j`$ of degree at most $`q`$ in $`d`$ variables have at most $`(2hq+3)^d`$ strict sign patterns. Take one point of each pattern in a ball of radius $`R`$ and choose $`\eta>0`$ small enough that

```math
 F(y)=(R^2-\|y\|^2)\prod_j f_j(y)^2-\eta\sum_i y_i^{2hq+4}
```

is positive at all these points. On the closed ball intersected with each weak sign condition the maximum is positive, hence interior with the prescribed strict signs. Each such maximum is a distinct critical point. On the critical set, each $`y_i^{2hq+3}`$ equals a polynomial of smaller total degree, by the partial derivative equation. Reduction of monomials therefore bounds the dimension of restricted polynomials by $`(2hq+3)^d`$. Polynomials interpolate arbitrary data on any finite set of distinct points, by projecting onto a separating line. This proves the count.

Take $`M\ge2`$ points of $`S`$ separated by $`\delta=N^{-1/2}`$. A uniform random central hyperplane separates a pair with probability equal to the angle divided by $`\pi`$, hence at least $`\delta/\pi`$. By a union bound $`h=\lceil3\pi\delta^{-1}\log M\rceil`$ hyperplanes can distinguish all points by strict signs. Applying the count to their linear forms composed with the polynomial parametrization gives $`M\le(2hq+3)^d`$. With $`z=(\log M)/d`$ we get $`z\le\log(Cq\sqrt N\,d z)`$ and hence $`\log M=O(d\log(2N))`$, using $`\log z\le z/2`$ for $`z\ge2`$. A maximal separated set is a net, without any compactness requirement on $`S`$.

Let $`v`$ be independent uniform signs scaled by $`1/\sqrt N`$. The tail $`\Pr(|v^\top x|>t)\le2e^{-Nt^2/2}`$ for each unit $`x`$, a union bound and the net error give an event $`G`$ of probability $`1-o(1)`$ on which

```math
 \sup_{x\in S}|v^\top x|^2\le C_0 d\log(2N)/N.
```

Thus for any $`v,w`$ in $`G`$ and the projection $`P`$ onto any possible span, $`|v^\top Pw|\le\|Pv\|\|Pw\|\le C_0d\log(2N)/N`$.

**Adaptive likelihoods.** Let $`W`$ be Gaussian on real symmetric matrices with independent coordinates of variance $`1/N`$ in a Frobenius orthonormal basis and mean zero. For a fixed signal $`D`$ take input $`8I+W+D`$ and include the random seed in the transcript. Pad early stops by zero queries. Let $`P_j`$ project onto the first $`j`$ query vectors' span. After subtracting the known shift the responses determine, and are determined by the corresponding products of, $`Z=W+D`$. By symmetry they reveal

```math
 \Pi_j Z=Z-(I-P_j)Z(I-P_j).
```

Here $`\Pi_j`$ is an orthogonal projection on symmetric matrices. Its range increases with $`j`$, and $`Q_j=\Pi_j-\Pi_{j-1}`$, with $`\Pi_0=0`$, is known before answer $`j`$. Conditional on earlier answers, $`Q_j Z`$ is Gaussian on its range with mean $`Q_jD`$ and covariance $`I/N`$. Indeed, the remaining orthogonal noise is isotropic conditionally, by induction using the orthogonal Gaussian decomposition at each predictable projection. A zero increment adds no information. Relative to signal zero the likelihood is therefore

```math
 L_D=\prod_{j=1}^{T}\exp\left(N\langle Q_jD,Q_jZ\rangle_F
                 -\tfrac N2\|Q_jD\|_F^2\right).
```

On the same transcript all projections agree for the likelihoods being compared. Orthogonality gives

```math
 L_D L_E=L_{D+E}\exp\left(N\langle\Pi_T D,\Pi_T E\rangle_F\right).
```

**Indistinguishability.** Mix signals $`D_v=\theta vv^\top`$ with $`\theta=96`$ and $`v`$ conditioned on $`G`$. Let $`L`$ denote the mixture likelihood. For $`P=P_T`$, $`\rho=v^\top w`$, $`z=v^\top Pw`$,

```math
 \theta^{-2}\langle\Pi_T D_v,\Pi_T D_w\rangle_F
 =\rho^2-(\rho-z)^2\le2|\rho|\,|z|.
```

The span bound holds for every transcript. We may thus bound the exponential before using $`\mathbb E_0L_{D_v+D_w}=1`$. With $`K=2\theta^2 C_0 d\log(2N)`$ we obtain

```math
 \mathbb E_0 L^2\le\Pr(G)^{-2}\mathbb E_{v,w} e^{K|\rho|},
```

where the last expectation uses unconditioned independent sign vectors. Since $`\Pr(\sqrt N|\rho|>x)\le2e^{-x^2/2}`$, the expectation is at most $`1+2\lambda\int_0^\infty e^{\lambda x-x^2/2}\,dx`$ for $`\lambda=K/\sqrt N`$. If $`T=o(\sqrt N/(q^2\log(2N)))`$, this tends to one. Total variation of the two transcript laws is at most $`\frac12\sqrt{\mathbb E_0L^2-1}=o(1)`$.

Yet $`\|W\|_2\le8`$ with probability $`1-o(1)`$. On a $`1/4`$-net of size at most $`9^N`$, all quadratic forms have magnitude at most four except with probability at most $`2\cdot9^N e^{-8N}`$, and passing to the sphere costs at most $`\|W\|_2/2`$. On this event the null input has norm at most 16 and the alternative has norm at least 96 by testing $`v`$. A factor-two estimate thresholded at 40 distinguishes them with success at least $`2/3-o(1)`$ under each law, a contradiction. The same reasoning excludes any subsequence with vanishing query ratio, proving the claimed lower bound.

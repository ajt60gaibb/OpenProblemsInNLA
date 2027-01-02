# SP-51 — An isometry for random block GLT symbols

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** On a standard probability space, start from fixed-block generalized locally Toeplitz (GLT) sequences selected on finite measurable partitions, with deterministic GLT symbols on each part. Close their matrix–symbol pairs under stochastic approximation as in Definition 3 and joint convergence of symbols in measure. After identifying sequences whose empirical singular-value laws converge in probability to a point mass at zero, is the symbol map an isometric star-algebra isomorphism onto all jointly measurable matrix fields modulo null sets, when distance on the matrix side is $`\limsup_n\mathbb E[N_n^{-1}\sum_j\min(1,s_j(A_n-B_n))]`$ for order $`N_n`$, and on symbols it is the analogous integral with normalized phase-space measure?

**Source.** Serra-Capizzano (2025), RP 1, Definition 3 and proposed Theorem 3, finite-partition construction. [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544).

## Proposed solution

Yes, with the same probability space for sequences and symbols. Let $`r`$ be the block size, $`\mu`$ the normalized phase-space measure and

```math
q_l(X)=l^{-1}\sum_{j=1}^l\min(1,s_j(X))
=\min_{X=R+N}\frac{\mathop{\mathrm{rank}}\nolimits  R+\|N\|_*}{l}.
```

Here $`\|\cdot\|_*`$ is the nuclear norm. The equality follows by best rank truncation at each rank and gives the triangle inequality. Denote the stated distances by $`d_M`$ and $`d_F`$, using $`\int q_r(F-G)\,d(\mathbb P\otimes\mu)`$ on symbols.

**The closure.** For $`0<\eta<1`$ the fraction $`f_\eta`$ of singular values above $`\eta`$ satisfies $`\eta f_\eta\le q_l\le\eta+f_\eta`$. Since $`q_l`$ is bounded by one, zero matrix distance is precisely convergence in probability of the difference laws to the point mass at zero. Symbol distance gives convergence in measure at fixed block size.

In Definition 3 the three error terms give $`d_M(A,B^{(m)})\le c(m)+\omega(m)+s(m)+2/m`$ by a union bound. Conversely, if these distances tend to zero, choose $`\eta_m\downarrow0`$ with $`\mathbb E q_{N_n}(A_n-B_{n,m})<\eta_m^3`$ for all sufficiently large $`n`$ depending on $`m`$, for large $`m`$. When $`q_{N_n}>\eta_m^2`$, an event of probability at most $`\eta_m`$, assign the whole difference to the exceptional term $`S`$. Else set $`S=0`$ and split at singular value $`\eta_m`$. The large part has rank fraction at most $`\eta_m`$ and the rest has norm at most $`\eta_m`$, measurably by spectral projection. These two bounds hold surely if both parts are zero on the exceptional event, satisfying the strict probability tests. Finitely many initial $`m`$ may use $`S`$ alone.

The ambient quotient of random sequences is complete. From a Cauchy sequence extract terms $`A^{(j)}`$ with successive distances below $`2^{-j-1}`$. Choose strictly increasing $`n_j`$ so that successive expected $`q_{N_n}`$ are at most $`2^{-j}`$ for $`n\ge n_j`$. Use $`A_n^{(j)}`$ on $`n_j\le n< n_{j+1}`$, filling earlier entries arbitrarily. The distance to $`A^{(j)}`$ is at most $`\sum_{i\ge j}2^{-i}`$ by telescoping. The symbol space is complete for convergence in measure.

**Identification.** Refine two finite partitions in common. On each part the difference has the deterministic block GLT singular-value distribution, giving $`d_M(A,B)=d_F(F,G)`$ by the test $`1-(1-s)_+`$ on nonnegative $`s`$. We use the deterministic algebra and distribution results in [Barbarino, Garoni and Serra-Capizzano, Chapter 4](https://epub.oeaw.ac.at/0xc1aa5572_0x003b41cb.pdf). Finite sums of products of continuous sampling functions, Fourier modes and constant blocks already supply a measure-dense set of deterministic symbols. Measurable rectangles generate the product sigma algebra and finite unions approximate measurable sets in measure. Thus finite probability partitions with deterministic symbols approximate every jointly measurable field. Their matrix sequences are Cauchy and have a limit by completeness. The distance identity extends by continuity to the entire closure, giving uniqueness modulo null sets and surjectivity.

**Products.** For $`C\ge1`$ singular-value truncation of $`Y`$ gives

```math
q_l(XY)\le Cq_l(X)+l^{-1}\#\{j:s_j(Y)>C\}.
```

The reverse-sided version follows by adjoints. Scalar multiplication is continuous since $`q_l(tX)\le\max(1,|t|)q_l(X)`$, so for a pair $`(A,F)`$ the upper limit of expected tail fractions above $`C`$ is bounded by $`d_M(A/C,0)=d_F(F/C,0)`$, tending to zero by dominated convergence. For approximants $`A^{(m)}\to A`$ the same bound holds after taking first the upper limit in $`n`$ then in $`m`$, by the triangle inequality. Apply the product bound to

```math
(A^{(m)}-A)B^{(m)}+A(B^{(m)}-B)
```

and take $`m\to\infty`$ before $`C\to\infty`$. This proves product continuity in the closure, including independence from representatives. On symbols multiplication is continuous in measure, and sums and adjoints are continuous on both sides. Thus the deterministic star-algebra identities persist.

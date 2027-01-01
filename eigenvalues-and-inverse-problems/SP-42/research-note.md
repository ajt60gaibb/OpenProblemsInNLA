# SP-42 — The lower edge for Gaussian Toeplitz covariance

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For a $`p\times n`$ matrix $`T_{ij}=g_{j-i}`$ with independent standard real Gaussian $`g_k`$ and $`p/n\to c\in(0,1)`$, determine the infimum of the support of the limiting empirical eigenvalue law of $`TT^T/n`$. Is it zero?

**Source.** Onatski & Kargin (2025), discussion of Bose et al. on p. 3. [*The smallest singular value of large random rectangular Toeplitz and circulant matrices*](https://arxiv.org/abs/2412.17091).

## Proposed solution

Yes. The proof applies even to any weak limit of the expected empirical laws. For existence of the deterministic law see Bose, Gangopadhyay and Sen, *Limiting spectral distribution of XX′ matrices* (2010), Theorems 1 and 4, as cited by Onatski and Kargin.

Put $`M=n+p-1`$. The differences from $`1-p`$ to $`n-1`$ form a complete residue system modulo $`M`$, so $`T`$ is the upper left block of a real Gaussian circulant $`C`$ of order $`M`$. In the Fourier basis $`CC^*/M`$ has diagonal entries $`W_l=W_{-l}`$. Grouping conjugate frequencies gives independent variables of mean one, exponential for paired frequencies and $`\chi_1^2`$ for self-conjugate ones, by orthogonality of the real Fourier coordinates.

For each unit Fourier vector $`v_j`$ of order $`p`$, pad with zeros to length $`M`$. Restoring the missing columns gives, for large $`n`$,

```math
v_j^*(TT^*/n)v_j\le(M/n)\sum_l W_l a_{jl}\le2\sum_l W_l a_{jl},
\qquad
a_{jl}=\frac1{Mp}\left|\sum_{r=0}^{p-1}e^{2\pi i r(j/p-l/M)}\right|^2.
```

Parseval gives $`\sum_l a_{jl}=1`$. If $`d_l`$ is circular distance from $`l`$ to $`Mj/p`$ modulo $`M`$, the geometric sum bound by $`\min(p,M/(2d_l))`$ yields $`a_{jl}\le C_c/(1+d_l)^2`$.

Fix $`0<\varepsilon<1`$. Choose $`K`$ so the total weight at $`d_l>K`$ is at most $`\varepsilon/8`$ uniformly. Include all frequencies at distance at most $`K`$ and their conjugates in one set. At most $`4K+4`$ independent variables occur there. The probability that all are below $`\varepsilon/4`$ is bounded below uniformly by a positive constant. Independently the outside weighted sum is at most $`\varepsilon/4`$ with probability at least $`1/2`$ by Markov's inequality. Thus each Rayleigh quotient is at most $`\varepsilon`$ with probability at least $`b(c,\varepsilon)>0`$.

Let $`P`$ be the spectral projection of $`TT^*/n`$ on $`[0,2\varepsilon]`$. Since $`TT^*/n\succeq2\varepsilon(I-P)`$, the preceding event gives $`v_j^*Pv_j\ge1/2`$. Summing expectations over the whole basis gives $`\mathbb E\,\mathop{\mathrm{tr}}\nolimits P/p\ge b(c,\varepsilon)/2`$. No independence between test vectors is required. The closed-set inequality for weak convergence passes this lower bound to every limit of expected laws. Convergence in probability to a deterministic law also entails convergence of expectations against bounded continuous tests. Nonnegativity and arbitrary $`\varepsilon`$ prove the assertion.

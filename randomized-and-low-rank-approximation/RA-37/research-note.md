# RA-37 — Adaptive forward queries for Schatten norms

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For fixed even $`p>4`$, does estimating $`\|A\|_{S_p}`$ to 10% relative error on every real $`n\times n`$ matrix with success probability $`2/3`$ require $`\Omega_p(n^{1-4/p})`$ adaptive queries $`x\mapsto Ax`$ without transpose access?

**Source.** Halikias, Hochstenbach & Townsend (2026), Schatten norm discussion and conclusion. [*Transpose-free linear algebra*](https://arxiv.org/abs/2606.01335).

## Proposed solution

Yes. We give the reduction to nonadaptive products and an explicit testing bound. See [Halikias et al., §7](https://arxiv.org/pdf/2606.01335#page=22) for the nonadaptive bound and [Sun et al., §2](https://doi.org/10.4230/LIPIcs.ICALP.2019.94) for related adaptation arguments in rank testing.

**Hiding a rotation.** Suppose the worst query count is $`T\le n`$. On a fixed input $`A`$, run the algorithm on $`AQ`$ with an independent hidden Haar orthogonal $`Q`$. Success is preserved on average by right invariance of the norm. Orthogonalize each query against the previously used directions $`u_i`$ and simulate $`Qu_i`$ by the successive columns of a Haar $`T`$-frame $`V`$. The answers are linear combinations of the corresponding columns of $`AV`$, which can all be acquired in advance. Indeed, conditional on the algorithm's coins and the exposed images, the remaining map between orthogonal complements is Haar. The next nonzero normalized residual therefore has a uniform image in the remaining complement. An in-span query needs no new column. Induction proves equality in law of the transcripts.

**Testing.** Let $`G`$ be a matrix of independent $`N(0,1/n)`$ entries, $`u`$ a vector of independent uniform signs divided by $`\sqrt n`$, and $`v\sim N(0,I/n)`$, all independent. Compare $`G`$ with $`G+\beta uv^\top`$ for $`\beta=64n^{1/p}`$. With probability tending to one, $`\|G\|_2\le10`$ and $`\|v\|\ge1/2`$. For the first assertion apply the Gaussian tail at five to pairs of points in two $`1/4`$-nets of size at most $`9^n`$, then absorb the resulting approximation error of at most $`\|G\|_2/2`$. The second follows by concentration of the squared norm. The null Schatten norm is then at most $`10n^{1/p}`$ and the alternative at least $`22n^{1/p}`$. Thresholding the estimate at $`15n^{1/p}`$ requires total variation distance at least $`1/3-o(1)`$.

For either input law the observations conditional on $`V`$ have the distribution of the first $`T`$ columns by right invariance. Write $`w`$ for the first $`T`$ entries of $`v`$. Conditioning the alternative on $`H=\{\|w\|^2\le100T/n\}`$ costs at most $`0.01`$ in total variation. For its likelihood ratio $`L`$ relative to the null, put $`a=\Pr(H)`$, use independent copies $`u',w'`$ and set $`\rho=u^\top u'`$. The Gaussian shift formula gives

```math
\begin{aligned}
\mathbb E_0 L^2
&=a^{-2}\mathbb E[\mathbf1_H\mathbf1_{H'}\exp(n\beta^2\rho w^\top w')]\\
&\le a^{-2}\mathbb E[\mathbf1_H\exp(n\beta^4\rho^2\|w\|^2/2)]
\le a^{-2}\mathbb E\exp(50T\beta^4\rho^2),
\end{aligned}
```

where we dropped the second indicator before integrating in $`w'`$. For $`Z=\sqrt n\,\rho`$, independent signs give $`\mathbb E e^{tZ}\le e^{t^2/2}`$. Averaging this bound with $`t=\sqrt{2\lambda}\,g`$ for an independent standard normal $`g`$ gives $`\mathbb E e^{\lambda Z^2}\le(1-2\lambda)^{-1/2}`$ for $`0\le\lambda<1/2`$. If $`T\le n^{1-4/p}/(10000\cdot64^4)`$ then $`50T\beta^4/n\le1/200`$. The original total variation distance is at most

```math
0.01+\tfrac12\sqrt{0.99^{-2}(1-1/100)^{-1/2}-1}<0.1,
```

contradicting the required separation.

# AI-06 — What does greedy QR gain on random data?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

At half rank the prediction has two very different consequences. Relative to the reference values below, the selected volume grows by a factor $`\exp((0.235+o(1))\sqrt n)`$, yet the fractional saving in squared projection error is only $`(0.940+o(1))/\sqrt n`$, in probability. A pivot search that substantially improves a volume criterion may barely change the error that matters for compression. This is a way to decide which objective justifies the communication cost on isotropic data.

## Proposed problem

Take a real $`n\times n`$ matrix with independent standard Gaussian entries or independent equiprobable signs. Normalize its columns to obtain $`A`$. Run exact column-pivoted QR, each time choosing the largest residual column norm and breaking ties by smallest original index. For fixed $`0< t<1`$ and $`k=\lfloor tn\rfloor`$, let $`S`$ contain the first $`k`$ pivots, let $`A_S=A[:,S]`$ and let $`P`$ project orthogonally onto its range. Define

```math
L_n=\log\det(A_S^TA_S)-\sum_{j=0}^{k-1}\log(1-j/n),\qquad
G_n=\frac{(n-k)^2}{n}-\Vert(I-P)A\Vert_F^2
```

with natural logs and $`\log 0=-\infty`$. Let $`b`$ be the continuous inverse first-passage boundary for standard Brownian motion $`W`$ started at zero such that $`\Pr(\inf\{v>0:W_v\ge b(v)\}>u)=1/(1+u)`$ for $`u>0`$.

**Conjecture.** For both laws,

```math
\frac{(L_n,G_n)}{\sqrt n}\xrightarrow{\mathbb P}
\left(D(t),(1-t)D(t)\right),\qquad
D(t)=\sqrt2\int_0^t b\left(\frac{s}{1-s}\right)\,ds.
```

The predicted pair at $`t=1/2`$ is approximately $`(0.470,0.235)`$.

## Where Brownian motion enters

The baselines replace every unselected squared residual norm after $`j`$ steps by $`1-j/n`$. For normalized Gaussian columns, conditional on those lengths, the surviving directions are independent and uniform in the remaining space. The next pivot removes the largest squared length. Each survivor then multiplies its squared length by an independent $`\mathop{\mathrm{Beta}}\nolimits((n-j-1)/2,1/2)`$ factor.

For a surviving column with squared residual norm $`Y_j`$, the ratio $`Y_j/(1-j/n)`$ is a martingale up to removal. Scaling its fluctuations by $`\sqrt{n/2}`$ suggests Brownian motion on the clock $`u=s/(1-s)`$, $`s=j/n`$. The required survival fraction is $`1-s=1/(1+u)`$.

## Evidence and a first test

At half rank and order 2048, the sample means of $`(L_n,G_n)/\sqrt n`$ were $`(0.4539,0.2257)`$ for Gaussians and $`(0.4545,0.2275)`$ for signs over 16 trials each. Floating-point ties may differ from the exact rule. First establish the moving-boundary limit for independent beta multipliers. Then test how adaptive selection changes the surviving directions for signs.

## Related work

See [Ekström and Janson](https://arxiv.org/abs/1508.07827) and [Klump, Theorem 1](https://doi.org/10.1007/s11009-023-10020-7).

<!-- navigation -->
[← AI-05](../AI-05/README.md) · [All AI-generated conjectures](../README.md) · [AI-07 →](../AI-07/README.md)
<!-- /navigation -->

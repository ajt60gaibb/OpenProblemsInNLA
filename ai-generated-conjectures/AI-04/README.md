# AI-04 — How much is a complex Gaussian column worth?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A real matrix acting on $`k`$ complex probes can require $`2k`$ real matrix-vector products. Would $`k+1`$ real products suffice if the basis will later be used to project an unknown, independently specified load? A small Frobenius error on the training matrix can coexist with a poor approximation to a particular load. A positive answer would give the same comparison for any fixed collection of downstream loads and any fixed nonnegative weights. It makes no promise about the worst direction chosen *after* seeing a sketch.

## Proposed problem

Let $`A`$ be any real $`m\times n`$ matrix of rank $`d\ge2`$. For the real or complex field $`\mathbb F`$, let $`\Omega_{\mathbb F,j}`$ be an $`n\times j`$ matrix of independent standard Gaussians over that field. A complex entry is $`(g+ih)/\sqrt{2}`$ for independent real standard normals $`g,h`$. Let $`P_{\mathbb F,j}`$ be the orthogonal projector onto the range of $`A\Omega_{\mathbb F,j}`$.

**Conjecture.** For every $`1\le k< d`$,

```math
\mathbb E P_{\mathbb C,k}\preceq\mathbb E P_{\mathbb R,k+1}.
```

## Why every direction matters

Conjugation symmetry makes the mean complex projector real. For each fixed $`b\in\mathbb R^m`$ the conjecture says

```math
\mathbb E\lVert (I-P_{\mathbb R,k+1})b\rVert_2^2
\le \mathbb E\lVert (I-P_{\mathbb C,k})b\rVert_2^2.
```

Taking $`b`$ to be each column of $`A`$ in turn and summing gives a comparison of mean squared Frobenius errors. That scalar inequality alone could miss a loss in an individual direction.

Let $`D=\mathop{\mathrm{diag}}\nolimits(\sigma_1,\ldots,\sigma_d)`$ contain the positive singular values. In the left singular basis the nontrivial diagonal entries of the mean projector are

```math
\mathbb E\big[\sigma_i^2 g_i (G^*D^2G)^{-1}g_i^*\big],\qquad g_i=G[i,:],
```

where $`G`$ is a standard Gaussian matrix with $`d`$ rows over the relevant field and with the corresponding sketch width. The sum of these scores increases by exactly one. A decrease in any one score would disprove the conjecture.

## Evidence and a first test

The real and imaginary parts of $`k`$ complex probes span a real space whose complexification contains the complex sketch. This gives a bound with $`2k`$ real probes and settles $`k=1`$. At $`k=d-1`$ the real range is complete. For equal nonzero singular values the two mean projectors are $`k/d`$ and $`(k+1)/d`$ times the range projector. The extra real column can be necessary. For $`A=\mathop{\mathrm{diag}}\nolimits(2,1)`$ the expected first leverage score with one probe is $`2/3`$ over $`\mathbb R`$ and $`4(3-\log 4)/9`$ over $`\mathbb C`$.

For 188 spectrum and width choices, all 2,074 estimated score differences favored the extra real column. The smallest margin was 12.25 estimated standard errors, using 30,000 paired draws per choice. A harder test is to separate the singular values into three widely spaced clusters and inspect the transition directions, where sample averages can miss rare events.

**Supporting argument.** [A scalar comparison for expected Frobenius error](frobenius.md).

## Related work

See [Tropp et al., Fact A.2](https://arxiv.org/abs/1609.00048).

<!-- navigation -->
[← AI-03](../AI-03/README.md) · [All AI-generated conjectures](../README.md) · [AI-05 →](../AI-05/README.md)
<!-- /navigation -->

# MI-47 — Largest supports stable under arbitrary block sign changes

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schatten norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Block entries introduce noncommuting products into the Schatten norm. A uniform support bound would show when scalar sparsity choices remain stable for matrix-valued data.

## Problem statement

Fix $`2< p<\infty`$. Do constants $`c_p,C_p>0`$ exist such that every $`n`$ admits $`I\subseteq[n]^2`$ of size at least $`c_p n^{1+2/p}`$ for which

```math
\|[\epsilon_{ij}X_{ij}]\|_{S_p}\le C_p\|[X_{ij}]\|_{S_p}
```

for every common block size, every complex block matrix supported on $`I`$, and every sign pattern?

## Relevance

This tests whether scalar sparsity guarantees survive block discretization independently of the internal degrees of freedom.

## References and status check

Li (2026), §1 after Thm. 3, complete unconditionality question. [*Optimal selection of matrix units and idempotent Schur multipliers*](https://hexagonmath.org/pdf/2612.04486v1).

The preprint obtains optimal support order for scalar entries. Its selection argument leaves size-independent block control open.

For $`p=4`$, use an incidence matrix of a finite projective plane padded to size $`n`$, taking the order to be a power of two comparable to $`\sqrt n`$ that fits. This gives order $`n^{3/2}`$ entries and no four-cycle. In the expansion of $`\mathrm{tr}((X^*X)^2)`$ every surviving term then uses each block sign an even number of times, so the norm is unchanged. The full range of exponents remains at issue.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Block sign changes at even exponents

The even exponents $`p=2s\ge4`$ are covered by earlier work. In [Harcharras, Neuwirth and Oleszkiewicz, Definition 2.3(b) and Theorem 4.2(b)](https://arxiv.org/pdf/math/0102211), complete $`\sigma(p)`$ sets have exactly the uniform sign bound on operator-valued entries needed here. The sharp square-support construction there cites Harcharras, *Studia Math.* 137 (1999), Theorem 4.8.

For an alternative proof of the order obstruction in Theorem 4.2, write $`E`$ for support size, $`d_i,e_j`$ for degrees, $`a=1/2-1/p`$ and $`X_{ij}=\max(d_i,e_j)^{-a}`$ on the support, zero elsewhere. The squared row lengths are at most $`d_i^{2/p}`$, and analogously for columns. Noncommutative Khintchine bounds the expected $`p`$th power of the Schatten norm after random signs by $`O_p(E)`$. Undoing a good signing gives $`\|X\|_{\rm op}\le C E^{1/p}`$ for a dimension-free $`C`$. Therefore

```math
\begin{aligned}
E&\le\sum_{ij}(d_i^a+e_j^a)X_{ij}\\
&\le\|X\|_{\rm op}\sqrt n
\left[(\sum_i d_i^{2a})^{1/2}+(\sum_j e_j^{2a})^{1/2}\right]\\
&\le 2C E^{1/2} n^{1/2+1/p}
\end{aligned}
```

by concavity. Thus $`E=O_p(n^{1+2/p})`$ even for scalar signs. Matching this order with uniform block control for general noneven exponents remains the issue.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-47 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

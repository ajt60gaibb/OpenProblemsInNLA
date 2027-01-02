# IE-34 — The leading constant for complete pivoting

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Elimination  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Closing the gap requires sharp control of many coupled pivots at once. The leading coefficient determines the scale of worst-case growth in an important benchmark for elimination strategies.

## Problem statement

Let $`g_n`$ be the worst largest-pivot to initial-max-entry ratio under exact complete pivoting on real nonsingular matrices of order $`n`$. Find $`\limsup_{n\to\infty}\log_2(g_n)/(\log_2 n)^2`$ and decide whether it is a limit.

## Relevance

The leading coefficient controls how much precision a worst-case guarantee actually costs.

## References and status check

Shah & Urschel (2026), Theorem 1.7 and §7. [arXiv 2608.19189](https://arxiv.org/abs/2608.19189).

**Editorial formulation.** This asks for the leading constant in the remaining gap. The lower coefficient is at least $`1/16`$ in base two. The upper bound $`n^{0.2079\ln n+O(1)}`$ has a larger coefficient. Quasipolynomial order itself is settled. [IE-03](../../linear-systems-and-elimination/IE-03/README.md) restricts the input to Hadamard matrices.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The leading constant for complete pivoting

The proposed asymptotic is $`\log g_n=(\log n)^2/(8\log 2)+O(\log n\log\log n)`$ in natural logs, giving a base-two limit of $`1/8`$. The upper argument refines the rank comparison of [Bisain, Edelman and Urschel](https://arxiv.org/abs/2312.00994). With $`i`$ rows left, let $`S_i`$ be the Schur complement, $`q_i=\log\|S_i\|_{\max}`$ and $`F_m=m^{-1}\sum_{i\le m}q_i`$. Hadamard’s bound gives $`F_m\le q_m+\frac12\log m`$ and $`F_{m-1}-F_m\le\log m/(2(m-1))`$. Applying these on the leading order-$`(b-a+1)`$ submatrix of $`S_b`$ in pivot order yields $`q_a-q_b\le C\log^2(2+b-a)`$ as a one-sided upper bound for $`a\le b`$.

For $`2m\le n`$, the trailing order-$`m`$ square of $`S_{m+\ell}`$ differs from $`S_m`$ by rank at most $`\ell`$. Thus $`\sigma_j(S_m)\le m\exp(q_{m+\ell})/\sqrt{j-\ell}`$ for $`\ell< j`$. Choose a **different** $`\ell=(j-h)_+`$ for each singular value, with $`h=\lceil m/\log^2m\rceil`$. Summing logarithms gives

```math
mF_m\le m\log m-\tfrac12\sum_{j=1}^m\log\min(j,h)
+hq_m+\sum_{\ell=1}^{m-h}q_{m+\ell}.
```

Replacing $`hq_m`$ by the missing last $`h`$ terms costs at most $`O(m)`$ by the one-sided bound. Since $`\sum_j\log\min(j,h)\ge m\log h-h`$, this gives $`F_m-F_{2m}\le\frac14\log m+O(\log\log(4m))`$. Dyadic summation and the initial Hadamard estimate give the proposed upper coefficient. Restricting to the leading square ending at the largest pivot also covers intermediate maxima.

The matching lower construction modifies [Shah and Urschel, §7](https://arxiv.org/abs/2608.19189v4). For $`A=L+n^{1/4}H`$ with $`L`$ diagonal in $`\{0,1\}`$, $`\|H\|_2\le1`$ and $`\|H\|_{\max}\le\sqrt{\log n/n}`$, introduce an orthogonal block $`W`$ of order $`m=\lceil n/\log^6n\rceil`$. Put $`\delta=n^{-1/4}`$, $`\alpha=n^{1/4}/\log^3n`$ and place $`\sqrt{\delta/s}\,GL`$ in the last $`s=\lceil n^{7/8}\rceil`$ rows of $`V`$, zero elsewhere, with $`G`$ standard Gaussian. For orthogonal $`Q`$ of order $`n+m`$ use

```math
K=\begin{pmatrix}W&WV\\-V^T&\delta A-V^TV\end{pmatrix},
\qquad B=\begin{pmatrix}I&\alpha Q\\-\alpha KQ^T&0\end{pmatrix}.
```

Eliminating the identity then $`W`$ leaves $`\alpha^2\delta A`$. The gain $`n^{1/4}/\log^6n`$ at order $`2(n+m)`$ would give the matching coefficient on iteration. This direction depends on the note’s simultaneous concentration estimates ensuring the prescribed pivots are legal at **every** intermediate step and preserving the bounds on $`H`$ for the next iteration. The final Schur complement identity alone does not certify the lower bound.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-34 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

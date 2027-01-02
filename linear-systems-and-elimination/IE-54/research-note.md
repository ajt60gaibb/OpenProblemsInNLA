# IE-54 — An inverse square in a spectral gap

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Take real symmetric $`A`$ with spectrum in $`[-\kappa,-1]\cup[1,\kappa]`$, $`b\ne0`$ and $`k\ge2`$. Before breakdown let $`Q_j`$ be the Lanczos basis of $`\mathcal K_j(A,b)`$ and $`T_j=Q_j^\top A Q_j`$. Is

```math
\min_{j\le k,\,T_j\text{ invertible}}\|A^{-2}b-Q_jT_j^{-2}Q_j^\top b\|_2
```

bounded by $`\mathop{\mathrm{poly}}\nolimits(k,\kappa)\min_{y\in\mathcal K_{k-1}}\|A^{-2}b-y\|_2`$ uniformly in dimension?

**Source.** Amsel et al. (2024 revision), §5 and Appendix E.2. [*Nearly Optimal Approximation of Matrix Functions by the Lanczos Method*](https://arxiv.org/abs/2303.03358).

## Proposed solution

Yes. One of the last two choices suffices, with comparison factor

```math
1+\kappa^2(\kappa+\sqrt{1+\kappa^2})^2.
```

Use the exact recurrence $`AQ_i=Q_iT_i+\beta_iq_{i+1}e_i^\top`$. If $`\beta_k=0`$, the invariant space gives the exact answer at $`k`$. Otherwise put $`\beta=\beta_k`$ and $`c=\sqrt{1+\beta^2}-\beta`$. For any unit eigenvector $`x`$ of $`T_i`$ with eigenvalue $`\lambda`$,

```math
1\le\|AQ_ix\|^2=\lambda^2+\beta_i^2|x_i|^2 .
```

If $`T_{k-1},T_k`$ had eigenvalues $`\lambda,\mu`$ of modulus less than $`c`$, with respective unit eigenvectors $`x,(u,a)`$, the common leading block would give

```math
2c> |(\mu-\lambda)x^\top u|
=\beta_{k-1}|x_{k-1}a|
> (1-c^2)/\beta=2c .
```

Choose $`j=k`$ if $`\sigma_{\min}(T_k)\ge c`$, and $`j=k-1`$ otherwise. Then $`\|T_j^{-1}\|\le c^{-1}`$. In the latter case $`\beta^2>1-c^2=2\beta c`$, so $`\beta>2/\sqrt5`$.

Take $`y\in\mathcal K_{k-1}`$, $`z=Ay`$ and $`r=b-Az`$. We have $`z\in\mathcal K_k`$, $`Q_j^\top z=T_jQ_j^\top y`$ and $`q_{k+1}^\top r=-\beta q_k^\top z`$. Consequently

```math
Q_j^\top b-T_j^2Q_j^\top y=
\begin{cases}
Q_j^\top r,&j=k,\\
(Q_j^\top-(\beta_{k-1}/\beta)e_j q_{k+1}^\top)r,&j=k-1.
\end{cases}
```

The second operator has norm $`\sqrt{1+\beta_{k-1}^2/\beta^2}\le\kappa/\beta`$, by expanding $`Aq_k`$. The function $`(t+\sqrt{1+t^2})^2/t`$ is increasing for $`t\ge2/\sqrt5`$ by logarithmic differentiation. In either case, multiplying by $`Q_jT_j^{-2}`$ thus gives

```math
\|Q_jT_j^{-2}Q_j^\top b-y\|\le(\kappa+\sqrt{1+\kappa^2})^2\|r\|.
```

Since $`\|r\|\le\kappa^2\|A^{-2}b-y\|`$, the triangle inequality and minimization give the assertion.

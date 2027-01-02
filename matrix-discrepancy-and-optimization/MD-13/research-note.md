# MD-13 — A global contraction for the unprojected Bures iteration

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For positive weights summing to one and $`\alpha I\preceq A_i,X_0\preceq\beta I`$, put $`H(X)=\sum_i w_i(X^{1/2}A_iX^{1/2})^{1/2}`$. Does $`X_{k+1}=X_k^{-1/2}H(X_k)^2X_k^{-1/2}`$ reduce the gap in

```math
\sum_iw_i\mathop{\mathrm{tr}}\nolimits(X+A_i)-2\mathop{\mathrm{tr}}\nolimits H(X)
```

by a factor $`\epsilon`$ within $`\mathop{\mathrm{poly}}\nolimits(\beta/\alpha)\log(2/\epsilon)`$ iterations, uniformly in matrix size?

**Source.** Afham (2026), abstract and introduction, unprojected variant. [arXiv 2609.03762](https://arxiv.org/abs/2609.03762).

## Proposed solution

Let $`F`$ be the displayed objective, $`F_*=\inf_{Y\succeq0}F(Y)`$ and $`\kappa=\beta/\alpha`$. We claim

```math
F(X^+)-F_*\le(1-1/\kappa)(F(X)-F_*)
```

for every $`X\succ0`$. In particular the proof needs no invariant lower spectral bound for the iterates. The update is the unprojected step in [Afham, (3)](https://arxiv.org/abs/2609.03762).

**Descent.** Put $`R=X^{1/2}`$ and $`T_i=R^{-1}(RA_iR)^{1/2}R^{-1}`$. Then $`T_iXT_i=A_i`$ and $`T=\sum_iw_iT_i`$ gives $`X^+=TXT\succ0`$. For any square factor $`L`$ of $`Y=LL^*`$, the $`i`$-th summand of $`F(Y)`$ is the minimum of $`\|L-M\|_F^2`$ over $`MM^*=A_i`$. Indeed the maximum cross term before doubling is $`\|A_i^{1/2}L\|_*`$ by polar decomposition. At $`X`$ take $`L=R`$ and $`M_i=T_iR`$, which realize the minima since $`RT_iR=(RA_iR)^{1/2}`$. Reusing these factors at $`L=TR=\sum_i w_iM_i`$ and completing the square gives

```math
F(X)-F(X^+)\ge\mathrm{tr}\,X(T-I)^2 .
```

**A dual bound.** For positive $`S_i`$ with $`\sum_i w_iS_i=I`$,

```math
F_*\ge\sum_iw_i\,\mathrm{tr}(A_i-A_iS_i^{-1}).
```

Indeed $`2\|A_i^{1/2}Y^{1/2}\|_*\le\mathrm{tr}(A_i S_i^{-1})+\mathrm{tr}(YS_i)`$ by factoring through $`S_i^{-1/2}S_i^{1/2}`$ and applying Frobenius Cauchy–Schwarz. Choose $`S_i=T^{-1/2}T_iT^{-1/2}`$ and put $`B=T^{1/2}-I`$. Expanding $`S_i^{-1}=(I+B)T_i^{-1}(I+B)`$ and using $`T_iXT_i=A_i`$ gives

```math
\begin{aligned}
F(X)-F_*&\le\mathrm{tr}\,X(I-T+2TB)+Q,\\
Q&=\sum_iw_i\,\mathrm{tr}(A_iBT_i^{-1}B).
\end{aligned}
```

Here only $`B`$ and $`T`$ need commute. By monotonicity of the square root $`T_i\succeq\sqrt\alpha R^{-1}`$, whence $`Q\le(\beta/\sqrt\alpha)\mathrm{tr}(RB^2)`$. Also $`R\succeq\sqrt\alpha T^{-1}`$. In a basis diagonalizing $`T`$, with eigenvalues $`t_j`$,

```math
t_j X_{jj}\ge t_jR_{jj}^2\ge\sqrt\alpha R_{jj}.
```

Multiply by the diagonal entries of $`B^2`$ and sum to obtain $`Q\le\kappa\,\mathrm{tr}(XTB^2)`$. Finally,

```math
I-T+2TB=(I+2T^{1/2})B^2,\qquad
I+2T^{1/2}+\kappa T\preceq\kappa(I+T^{1/2})^2 .
```

Thus $`F(X)-F_*\le\kappa\,\mathrm{tr}\,X(T-I)^2`$. Combining with descent proves the claim, and $`\lceil\kappa\log(1/\epsilon)\rceil`$ steps suffice for $`0<\epsilon<1`$.

# RA-21 — Minimax sketched least squares by reflection

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Fix $`r+1<\ell< n`$. From $`(S,SA,Sb)`$ alone, with $`S\in\mathbb R^{\ell\times n}`$ oblivious and full row rank, is the smallest possible worst-case ratio $`\mathbb E\|A\hat x-b\|_2^2/\min_x\|Ax-b\|_2^2`$ equal to $`1+\frac{n-\ell}{n-r}\frac{r}{\ell-r-1}`$ over full-column-rank $`A\in\mathbb R^{n\times r}`$ and inconsistent $`b`$, even allowing arbitrary randomized decoders?

**Source.** Epperly & Webber (2026), Conjecture 7.1(a) and Theorems 2.1–2.2. [*Sharp analysis of sketched least squares and randomized low-rank approximation*](https://arxiv.org/abs/2605.19096).

## Proposed solution

Yes. The upper bound is [Epperly and Webber, Theorem 2.1](https://arxiv.org/abs/2605.19096). Here is a lower bound for every decoder. The reflection idea is related to [RA-22](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-22), but here we must also translate the regression coefficient.

Take $`A=U`$, a Haar $`n\times r`$ frame, and $`b=Ux+z`$, where conditionally on $`U`$ the vector $`z`$ is uniform on the unit sphere of $`\ker U^\top`$. Independently take $`x`$ uniform in the ball $`B_M`$ of radius $`M`$ in $`\mathbb R^r`$. The squared optimal residual is one, and the realized ratio is $`1+\|\hat x-x\|^2`$.

Condition on all randomness used by the sketch and the decoder. Write $`T=(SS^\top)^{-1/2}S`$, $`D=TU`$, $`P=DD^\dagger`$ and $`h=D^\dagger Tz`$. Almost surely $`D`$ has full column rank, as seen below. Let $`J`$ negate the space

```math
L=\mathrm{im}\big((I-UU^\top)T^\top D\big)
```

and fix its orthogonal complement. Then $`J`$ preserves the conditional sphere, $`TL\subseteq\mathrm{im}\,D`$ since $`T(I-UU^\top)T^\top D=(I-DD^\top)D`$, and $`Tw\perp\mathrm{im}\,D`$ for $`w\in L^\perp\cap\ker U^\top`$. Thus $`TJz=(I-2P)Tz`$. The involution

```math
(x,z)\longmapsto(x+2h,Jz)
```

preserves $`Tb`$, hence $`Sb`$ and all observations. Restricted to pairs for which both coefficients belong to $`B_M`$, it preserves the product measure by translation and orthogonal invariance. The decoder outputs the same value on the pair. Its two squared coefficient errors average at least $`\|h\|^2`$. The worst ratio is therefore at least

```math
1+\mathbb E\left[\|h\|^2
\frac{\mathrm{vol}(B_M\cap(B_M-2h))}{\mathrm{vol}(B_M)}\right].
```

The fraction tends to one for every fixed $`h`$. Fatou's lemma gives the lower bound $`1+\mathbb E\|h\|^2`$.

Since $`\mathbb E[zz^\top\mid U]=(I-UU^\top)/(n-r)`$,

```math
\mathbb E[\|h\|^2\mid S,U]=
\frac{\mathrm{tr}((D^\top D)^{-1})-r}{n-r}.
```

Rotate coordinates so $`T`$ takes the first $`\ell`$ rows. Write $`U=G(G^\top G)^{-1/2}`$ with $`G`$ standard Gaussian, and let $`G_1`$ be its first $`\ell`$ rows. These have full column rank almost surely. By cyclicity and independence of the remaining rows,

```math
\mathbb E_U\mathrm{tr}((D^\top D)^{-1})
=r+(n-\ell)\mathbb E\mathrm{tr}((G_1^\top G_1)^{-1})
=r+\frac{(n-\ell)r}{\ell-r-1}.
```

Indeed each inverse-Gram diagonal entry is the reciprocal squared distance of one column from the span of the others. That squared distance has the chi-square law with $`\ell-r+1`$ degrees of freedom. Substitution gives the claimed ratio.

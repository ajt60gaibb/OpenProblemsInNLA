# IE-44 — One LSQR step per refinement

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For nonsingular real square $`A`$ with $`\kappa_2(A)u\ll1`$ and $`\kappa_2(AP^{-1})\le C`$, assume backward-stable applications of $`A,A^\top,P^{-1},P^{-\top}`$. Starting at zero, approximately solve $`AP^{-1}y=b-Ax`$ by standard LSQR from zero, then set $`x\gets x+P^{-1}y`$. Can a schedule of these refinements guarantee normwise backward stability in the working precision with $`O(\log(1/u))`$ total LSQR steps?

**Source.** Epperly, Greenbaum & Nakatsukasa (2025), §1.3 following Thm. 1.1 and §6. [*Stable algorithms for general linear systems by preconditioning the normal equations*](https://arxiv.org/abs/2502.17767).

## Proposed solution

Yes, for fixed $`C`$. Recompute the residual and perform **one** LSQR step from zero per correction. This schedule makes no assertion about an uninterrupted LSQR run.

Write $`B=AP^{-1}`$, $`a=\|B\|_2`$, $`K=\kappa_2(A)`$. Use $`g=d_nu`$ to cover dimension factors in the assumed stable actions and usual vector and norm operations, with $`d_n\ge1`$. Exclude overflow and underflow and take $`gK`$ sufficiently small depending on $`C`$. Since $`\|P^{-1}\|\le\|A^{-1}\|a`$, applying either $`B`$ or $`B^\top`$ to $`v`$ incurs error at most $`(2g+g^2)Ka\|v\|`$.

For the computed nonzero right-hand side $`f`$, the exact first LSQR step is

```math
\begin{aligned}
\beta&=\|f\|,\quad s=f/\beta,\quad w=B^\top s,\quad\alpha=\|w\|,\quad v=w/\alpha,\\
h&=Bv-\alpha s,\quad \rho=\|(\alpha,\|h\|)\|_2,\quad y=(\alpha/\rho)(\beta/\rho)v .
\end{aligned}
```

This is the Givens solve on the first bidiagonal column. It never requires normalizing $`h`$. Since $`s^\top Bv=\alpha`$, we have $`\rho=\|Bv\|`$ and $`a/C\le\alpha,\rho\le a`$. Thus

```math
\|f-By\|=\beta\sqrt{1-\alpha^2/\rho^2}\le (1-1/(2C^2))\beta.
```

Rounding changes $`s`$ by $`O(g)`$, then $`w,\alpha`$ by $`O(gK)a`$, hence $`v`$ by $`O_C(gK)`$. The product bound and subtraction now give absolute errors $`O_C(gK)a`$ in $`h,\|h\|,\rho`$, using the Lipschitz property of norms even at zero. Both computed denominators stay above $`a/(2C)`$, so $`\|\widehat y-y\|=O_C(gK)\beta/a`$.

At step $`i`$, let $`r_i=b-Ax_i`$, $`D_i=\|b\|+\|A\|\|x_i\|`$. Recomputing gives $`\|f-r_i\|=O(g)D_i`$. If $`f=0`$, stop. Rounding the update $`x_i+P^{-1}\widehat y`$ gives

```math
\begin{aligned}
\|A(x_{i+1}-x_i)-By\|
&\le a\|\widehat y-y\|+O(g)\|A\|(\|x_i\|+\|P^{-1}\|\|\widehat y\|)\\
&\le O_C(gK)\|f\|+O(g)D_i .
\end{aligned}
```

Absorbing the first term in the contraction yields
$`\|r_{i+1}\|\le(1-1/(4C^2))\|r_i\|+c_CgD_i`$.
Put $`D_*=\|b\|+\|A\|\|A^{-1}b\|`$. Since $`|D_i-D_*|\le K\|r_i\|`$, we may replace $`D_i`$ by $`D_*`$ at the cost of halving the contraction decrement. After $`t=\lceil8C^2\log(1/u)\rceil`$ steps from zero,

```math
\|r_t\|\le u\|b\|+8C^2c_CgD_*\le(1+8C^2c_C)g(D_t+K\|r_t\|).
```

Absorb the last residual term to obtain normwise backward error $`O_C(g)`$. Early termination gives this directly, and a zero original right-hand side needs no iterations.

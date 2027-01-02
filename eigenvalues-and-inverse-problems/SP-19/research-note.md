# SP-19 — An input test for shifted tridiagonal representations

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Give verifiable input conditions on a real symmetric tridiagonal $`T`$ under which a specified floating-point multiple relatively robust representations algorithm computes $`k`$ requested eigenpairs in $`O(nk)`$ operations with $`O(nu\|T\|_2)`$ residuals and $`O(nu)`$ pairwise loss of orthogonality, including spectra with tight clusters.

**Source.** Amsel et al. (2026), Simons workshop, Problem 3.7. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

## Proposed solution

We give sufficient conditions for a selected-eigenpair variant of MRRR. The shifted representations store the tridiagonal entries, an option discussed in [Demmel et al., §2.1](https://arxiv.org/abs/2610.30227). Each requested rank follows its own branch from a common root. No guarantee is proposed for a particular library implementation.

Assume stored binary inputs, relative roundoff at most $`u=2^{-p}`$ in arithmetic and square root, sufficient exponent range, $`p\le16n`$, and $`nu`$ sufficiently small. Write $`t_j`$ for the diagonal, $`e_{jl}`$ for adjacent entries, and $`M`$ for the largest absolute entry. Take $`n\ge2`$, $`M>0`$. For each requested rank choose the corresponding position $`i`$ in the sorted diagonal. Require uniqueness of $`t_i`$. Put

```math
d=\tfrac14\min_{j\ne i}|t_j-t_i|,\quad
\sigma=t_i-d,\quad a_j=(t_j-t_i)+d,\quad H_j=|a_j|.
```

With $`\nu=1/32`$ require $`|e_{jl}|\le\nu\sqrt{H_jH_l}`$ on every edge. For a conservative floating-point test replace $`\nu`$ by $`\nu/2`$. Selection by median of medians and the scans take linear time. The computed minimum has relative error at most $`u`$. Store the shift as the pair $`(t_i,d)`$, set $`a_i=d`$ and respect the parentheses elsewhere. Since $`H_j\ge3d`$ off the center, $`(|t_j-t_i|+d)/H_j\le5/3`$ there. This gives componentwise relative error $`O(u)`$ and justifies the safety factor.

**Representation tree.** At the root $`T+64MI`$ the whole spectrum lies in $`[61M,67M]`$, a single relative cluster at threshold $`1/4`$. Relative changes of size $`\xi`$ in the entries change the eigenvalues relatively by $`O(\xi)`$ and preserve the full projector. Construct each child $`T-\sigma I`$ directly from the retained input. The quadratic form lies between those of the diagonal matrices with entries $`a_j\pm2\nu H_j`$ by the edge bounds. Both endpoints increase with $`a_j`$. By min-max the selected eigenvalue lies within $`2\nu d`$ of $`d`$, with all others negative or at least $`3(1-2\nu)d`$. Thus this child isolates the requested rank.

**Twisted factorization.** For $`x\in I=[7/8,9/8]`$ restrict to $`|j-i|\le m`$ and eliminate inward from each end after subtracting $`dxI_n`$. With $`l`$ the outward neighbor define

```math
P_j=a_j-dx-e_{jl}^2/P_l,\qquad
F_m(x)=1-x-\sum_{j=i\pm1}e_{ij}^2/(dP_j),
```

omitting missing terms. Compute derivatives by differentiating these recursions. For analysis let $`\pi_j=P_j/H_j`$, $`c_{jl}=e_{jl}^2/(H_jH_l)\le\nu^2`$. Then

```math
\pi_j=\mathop{\mathrm{sgn}}\nolimits (a_j)-(d/H_j)x-c_{jl}/\pi_l,\qquad
\pi_j'=-d/H_j+c_{jl}\pi_l'/\pi_l^2.
```

The uncorrected first expression has modulus at least $`5/8`$. Induction gives $`1/2\le|\pi_j|\le2`$, $`-1\le\pi_j'\le0`$ and $`|\pi_j''|\le1`$ since $`4\nu^2(1+4)<1`$. Thus with $`\rho=4\nu^2`$,

```math
|F_m-(1-x)|\le\rho,\quad -2\le F_m'\le-1,\quad |F_m''|\le40\nu^2<1/16.
```

There is a unique zero $`x_m`$ in $`I`$. At full width $`x_*`$ gives the desired shifted eigenvalue $`dx_*`$. Cutting off a tail changes the outermost retained scaled pivot by at most $`2\nu^2`$, attenuated by at most $`\rho`$ per step. Including both sides gives $`|x_m-x_*|\le\rho^{m+1}`$.

Round the unscaled recurrences, evaluating each quotient of a square as division followed by multiplication. After scaling for analysis every local summand has bounded magnitude and acquires a factor $`1+O(u)`$. For computed scaled pivots of modulus at least $`1/3`$ and derivatives bounded by two, subtraction of the exact recursions gives

```math
|\Delta\pi_j|\le9\nu^2|\Delta\pi_l|+O(u),\quad
|\Delta\pi_j'|\le9\nu^2|\Delta\pi_l'|+O(\nu^2|\Delta\pi_l|+u).
```

Geometric summation proves both errors $`O(u)`$, closing the induction and giving absolute errors $`O(u)`$ in $`F_m,F'_m`$.

Start at one and perform one rounded Newton step projected onto $`I`$ per width $`m=1,2,4,\ldots`$ through the first $`4m\ge p`$. Taylor's formula and the truncation bound give errors relative to $`x_*`$ satisfying

```math
E_m\le E_{\rm prev}^2/16+2\rho^{m+1}+Cu
\le \rho^{m/2}+2Cu .
```

The second inequality follows by induction from initial error at most $`\rho`$. Thus the final error is $`O(u)`$ and the sum of widths is $`O(p)=O(n)`$. Return $`t_i+d(x-1)`$, accurate to $`O(u\|T\|)`$.

**Inverse iteration.** Recompute full pivots at the final $`x`$. Solve the off-center equations outward with $`w_i=1`$, $`w_j=-(e_{jr}/P_j)w_r`$ for the inward neighbor $`r`$. At $`x_*`$ this gives an exact eigenvector. Scaling each component by $`\sqrt{H_j/d}`$ gives exact multipliers of modulus at most $`2\nu`$. The computed multipliers including product rounding differ by $`O(\nu u)`$ by the pivot and derivative bounds. Telescoping products and undoing the scaling gives error $`O(u\,l(3\nu)^l)`$ at distance $`l`$. The same pivot and vector estimates with $`u`$ replaced by a small entrywise relative perturbation $`\xi`$ of the child, keeping the analysis scales fixed, give an $`O(\xi)`$ displacement of the scaled zero by monotonicity and of the normalized vector by summability. This establishes relative robustness for the selected singleton. Ordinary normalization costs $`O(nu)`$ in norm. Comparing with the exact orthogonal vectors yields the required residuals and pairwise orthogonality in $`O(nk)`$ work.

For even $`p`$ large take $`s=\lfloor p/4\rfloor`$, diagonal $`1,0,1+2u,0,\ldots,0,1+2su,2`$ and every edge $`2^{-9}\sqrt u`$. Select the ranks near one. Each $`d=u/2`$, and every edge joins a site with $`H_j\ge1/2`$ to one with $`H_l\ge u/2`$, so the conservative test passes. Successive gaps are of order $`u`$ although the off-diagonals have order $`\sqrt u`$.

# SP-58 — A strong limit with trace-class blocks

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`F(x,t)=\sum_{|j|\le b}F_j(x)e^{ijt}`$ have trace-class coefficients smooth in trace norm on $`[0,1]`$ acting on a separable Hilbert space. Put $`K_n=[F_{i-j}((i+j)/(2n))]_{i,j=0}^{n-1}`$. Assume $`I+F`$ and $`I+K_n`$ are Hermitian uniformly bounded below by $`\delta I>0`$. Find the limit, or show failure of convergence, of

```math
\log\det_F(I+K_n)-\frac{n}{2\pi}\int_0^1\int_{-\pi}^{\pi}\log\det_F(I+F(x,t))\,dt\,dx,
```

using Fredholm determinants.

**Source.** Serra-Capizzano (2025), RP 5, operator-valued specialization of the strong limit problem of Bourget et al. [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544).

## Proposed solution

The limit exists. Choose $`R>1+\sum_j\sup_x\|F_j(x)\|_1`$, where the subscript denotes trace norm. Set $`r=1-1/R`$ and $`C_j=r\mathbf1_{\{j=0\}}I-F_j/R`$. For each $`k\ge1`$ take all integer paths $`w=(s_0=0,s_1,\ldots,s_k=0)`$ with steps of size at most $`b`$. Put $`m_w=\min s_l`$, $`M_w=\max s_l`$, $`e_l=s_{l-1}-s_l`$, $`d_l=(s_{l-1}+s_l)/2`$. In the indicated order, at argument $`x`$, define

```math
\begin{aligned}
p_w(x)&=\mathop{\mathrm{tr}}\nolimits \big(C_{e_1}\cdots C_{e_k}-\mathbf1_{\{w=0\}}r^k I\big),\\
u_w(x)&=\sum_{l=1}^k d_l\mathop{\mathrm{tr}}\nolimits 
\big(C_{e_1}\cdots C_{e_{l-1}}C'_{e_l}C_{e_{l+1}}\cdots C_{e_k}\big).
\end{aligned}
```

Here $`w=0`$ denotes the path identically zero, and subtraction precedes taking the trace. The answer is

```math
-\sum_{k\ge1}\frac1k\sum_w\left[
(1/2+m_w)p_w(0)-(1/2+M_w)p_w(1)+\int_0^1u_w(x)\,dx
\right].
```

**Expansion.** Write $`D_n=rI-K_n/R`$, $`C(x,t)=rI-F(x,t)/R`$ and $`L_x=[C_{i-j}(x)]_{i,j\in\mathbb Z}`$. By the lower bounds and the choice of $`R`$ all these operators and $`r`$ have norm at most $`\rho=1-\min(1,\delta)/R<1`$. Let $`g_k(x)=\mathop{\mathrm{tr}}\nolimits ((L_x^k)_{00}-r^k I)`$. This is both $`\sum_w p_w(x)`$ and the phase average of $`\mathop{\mathrm{tr}}\nolimits (C(x,t)^k-r^kI)`$. Subtract the scalar log series before taking traces. The given difference becomes $`-\sum_{k\ge1}\Delta_{k,n}/k`$, with

```math
\Delta_{k,n}=\mathop{\mathrm{Tr}}\nolimits (D_n^k-r^kI)-n\int_0^1g_k(x)\,dx.
```

The power difference factorization gives trace-norm convergence for fixed $`n`$ since $`D_n-rI`$ is trace class, and similarly for the symbol.

For fixed $`k`$ a path starting at $`i`$ must satisfy $`-m_w\le i\le n-1-M_w`$. Its factors are evaluated at $`(i+d_l)/n`$. Taylor expansion in trace norm after scalar subtraction gives $`p_w(i/n)+n^{-1}u_w(i/n)+O_k(n^{-2})`$. The left Riemann sum correction $`(p_w(0)-p_w(1))/2`$, with the first $`-m_w`$ and last $`M_w`$ samples removed, gives exactly the displayed endpoint terms. The other sum gives the integral.

**Uniform summability.** For the embedding $`E_i`$ into site $`i`$, and $`D=D_n`$ or $`L_x`$, we have $`\|(D-rI)E_i\|_1\le C_0`$ by finite bandwidth. Thus $`\|E_i^*(D^k-r^kI)E_i\|_1\le C_0k\rho^{k-1}`$. The at most $`2kb`$ boundary sites therefore contribute $`O(k^2\rho^{k-1})`$ to the comparison with $`g_k(i/n)`$.

Elsewhere compress both $`D_n`$ and the frozen Laurent matrix $`L_{i/n}`$ to the window of radius $`kb`$ about $`i`$. This preserves the central block of the $`k`$th power. The compressions differ by $`O(k^2/n)`$ in trace norm since $`O_b(k)`$ blocks differ by $`O(k/n)`$ each. Both have norm at most $`\rho`$, so telescoping gives central trace error $`O(k^3\rho^{k-1}/n)`$. Finally differentiating the symbol gives $`\|g_k'\|_\infty=O(k\rho^{k-1})`$, bounding the Riemann sum error as well. In total $`\sup_n|\Delta_{k,n}|\le C_1(1+k)^3\rho^{k-1}`$. This justifies passing to the limit and gives absolute convergence after grouping by length.

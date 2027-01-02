# RA-42 — An optimal order of growth for spanning a near-best plane

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For fixed $`p>2`$, $`0<\varepsilon<1`$ and vectors $`a_i\in\mathbb R^d`$ spanning at least $`k`$ dimensions, can $`O_p(k/\varepsilon)`$ of them span a space containing a $`k`$-plane $`F`$ with $`\sum_i\mathop{\mathrm{dist}}\nolimits(a_i,F)^p`$ within $`1+\varepsilon`$ of the minimum over linear $`k`$-planes?

**Source.** Woodruff & Yasuda (2024), Def. 1.8 and Question 1.11. [arXiv 2406.02432](https://arxiv.org/abs/2406.02432).

## Proposed solution

**Approximation by a common linear map.** Let $`F_*`$ be a minimizing plane, which exists by compactness. Write $`x_i=P_{F_*}a_i`$, $`e_i=a_i-x_i`$ and $`O=\sum_i\|e_i\|^p`$. If $`O=0`$ select an input basis. Otherwise let $`S`$ be the span of the inputs selected so far. For linear maps $`Y:F_*\to S`$ set $`f(Y)=\sum_i\|a_i-Yx_i\|^p`$. Even allowing range in the entire ambient space, $`f\ge O`$ because the range has dimension at most $`k`$. Equality holds at the inclusion. Thus for every linear map $`D`$ on this domain,

```math
 \sum_i\langle\phi(e_i),Dx_i\rangle=0,\qquad \phi(y)=\|y\|^{p-2}y.
```

**Initialization.** Select a basis among inputs with $`e_i=0`$. For the others put $`z_i=x_i/\|e_i\|`$. Choose a multiset $`J`$ of $`2k`$ indices maximizing the determinant of $`M=\sum_{j\in J}z_jz_j^\top`$ on the span of these candidates. Skip this selection for the zero span. Otherwise $`M`$ is invertible there and $`z_i z_i^\top\preceq M`$ for every candidate. Indeed, the selected leverages $`l_j=z_j^\top M^{-1}z_j`$ sum to the span dimension, at most $`k`$. For a selected $`j`$ with $`l_j\le1/2`$, swapping it for $`i`$ gives determinant ratio

```math
 (1-l_j)(1+l_i)+(z_j^\top M^{-1}z_i)^2\le1,
```

so $`l_i\le1`$. Add the actual inputs indexed by $`J`$. The potential $`\mathrm{tr}((I-P_S)M)`$ is at most $`2k`$, since each selected $`z_j`$ is within one of $`a_j/\|e_j\|`$. Whenever $`\|(I-P_S)z_i\|>2`$ add $`a_i`$. For the enlarged span $`S'`$ the distance drops to at most one, and

```math
 \mathrm{tr}((P_{S'}-P_S)M)\ge z_i^\top(P_{S'}-P_S)z_i>3.
```

Hence fewer than $`4k`$ selections suffice for $`Y=P_S|_{F_*}`$ to satisfy $`\|a_i-Yx_i\|\le3\|e_i\|`$ everywhere.

**A contraction controlling curvature.** At any subsequent step write $`f=f(Y)`$, $`\Delta=f-O>0`$, $`h_i=x_i-Yx_i`$ and $`r_i=e_i+h_i`$. Define

```math
\begin{aligned}
 C&=\sum_i\|r_i\|^{p-2}r_i r_i^\top,\\
 H&=\sum_i\|r_i\|^{p-2}r_i h_i^\top,\\
 W&=\sum_i(\|r_i\|+\|h_i\|)^{p-2} h_i h_i^\top .
\end{aligned}
```

Then $`\mathrm{tr}\,C=f`$ and $`\mathrm{rank}\,H\le k`$ since the $`h_i`$ are images of the $`x_i`$ under a common linear map. Convexity at $`r_i`$ gives $`\mathrm{tr}\,H\ge\Delta/p`$. Also, using stationarity at the inclusion,

```math
 \mathrm{tr}\,H=\sum_i\langle\phi(r_i)-\phi(e_i),h_i\rangle
 \ge c\,\mathrm{tr}\,W,\qquad c=1/(4\cdot6^{p-2}).
```

Indeed $`D\phi(y)\succeq\|y\|^{p-2}I`$. On the quarter of the segment closest to the endpoint of larger norm, the norm is at least half that endpoint norm, hence at least $`(\|r_i\|+\|h_i\|)/6`$. Integrate along the segment.

Maximize $`\Psi(L)=\mathrm{tr}(HL^\top)-\frac12\mathrm{tr}(LWL^\top)`$ over the compact set of linear contractions on the ambient space. For a maximizer put $`K=HL^\top`$. Left multiplication of $`L`$ by $`\exp(tZ)`$ for arbitrary skew $`Z`$ preserves the constraint and the quadratic term. Stationarity at zero gives $`K=K^\top`$. Left multiplication by $`I-tvv^\top`$ for unit $`v`$ and $`0\le t\le1`$ gives a nonpositive right derivative, hence $`K\succeq LWL^\top`$. Cauchy–Schwarz gives

```math
 (v^\top K v)^2\le(v^\top C v)(v^\top LWL^\top v)
 \le(v^\top C v)(v^\top K v),
```

so $`K\preceq C`$. Comparison with $`cI`$ gives $`\mathrm{tr}\,K\ge\Psi(L)\ge\Psi(cI)\ge c\Delta/(2p)`$.

**One more input.** Average over nonzero residual directions $`v_i=r_i/\|r_i\|`$ with weights $`\|r_i\|^p/f`$. Since $`K`$ has rank at most $`k`$, some $`v=v_i`$ satisfies

```math
 v^\top K v\ge\frac{\mathrm{tr}(CK)}f
 \ge\frac{\mathrm{tr}(K^2)}f\ge\frac{c^2\Delta^2}{4p^2 kf}.
```

Adding $`a_i`$ puts $`v`$ in the enlarged span. Set $`\lambda=1/(p-1)`$ and $`Y'x=Yx+\lambda vv^\top L(x-Yx)`$. The Hessian of $`\|y\|^p`$ has norm at most $`p(p-1)\|y\|^{p-2}`$, and the displacement of residual $`j`$ has length at most $`\|h_j\|`$. Taylor's bound yields

```math
\begin{aligned}
 f(Y')&\le f-p\lambda v^\top K v+
 \tfrac12 p(p-1)\lambda^2 v^\top LWL^\top v\\
 &\le f-\frac{c^2}{8p(p-1)}\frac{\Delta^2}{kf}.
\end{aligned}
```

Since $`f\le3^p O`$ throughout, the positive relative gap $`\delta=\Delta/O`$ decreases by at least $`c^2\delta^2/(8p(p-1)3^p k)`$ per step. Unless it reaches zero, its reciprocal increases by at least $`c^2/(8p(p-1)3^p k)`$. Thus $`O_p(k/\varepsilon)`$ steps suffice. Add at most $`k`$ more inputs if needed to make $`\dim S\ge k`$, then extend the range of $`Y`$ inside $`S`$ to a $`k`$-plane. Its distances are bounded by the final residual norms. The construction proves existence and uses the optimal plane in the argument.

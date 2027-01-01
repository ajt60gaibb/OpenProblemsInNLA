# IE-52 — Does a gap between spectral and numerical radii force faster convergence?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Anderson acceleration  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Strict contraction at the asymptotic rate must hold over every residual trajectory, including those that repeatedly approach extremal numerical-range directions. This would clarify the role of nonnormality in Anderson acceleration.

## Problem statement

Let $`W`$ be a real matrix with $`\|W\|_2<1`$ and $`\rho(W)< w(W)=\max_{\|v\|_2=1,\,v\in\mathbb C^n}|v^*Wv|`$. For each fixed $`m\ge1`$, must there exist $`\eta(W,m)< w(W)`$ bounding $`\limsup_k\|r_k\|_2^{1/k}`$ for every initial residual of ordinary Anderson acceleration on $`x=Wx+b`$ with window $`m`$? Here $`r_k=Wx_k+b-x_k`$. Choose an affine combination of the most recent $`\min(m+1,k+1)`$ iterates minimizing the Euclidean norm of the corresponding residual, then apply the fixed-point map to that combination.

## Relevance

This would give a strict convergence guarantee for nonnormal problems even when the numerical range suggests a slower rate.

## References and status check

Lerman & Zhang (2026), Thms. 5.1 and 5.4, Table S3 and conclusion. [*When Windowed Anderson Acceleration Converges Faster*](https://arxiv.org/abs/2610.30073).

The paper establishes the bound with $`w(W)`$ and strict improvement under an additional moment condition. The supplementary periodic-orbit argument leaves general trajectories open.

## Solution claim — 2026-12-31

[Issue #545](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/545) by `magna2645` reports the following result and discloses AI assistance.

For $`\rho(W) < w=w(W) < 1`$ and each fixed $`m\ge 1`$, there exist $`K < \infty`$ and $`0 < \eta < w`$ such that $`\|r_k\|\le K\eta^k\|r_0\|`$ for all initial residuals.

The argument builds on Lerman and Zhang's Fourier estimates and their rigidity proof for scaled-periodic runs. To remove periodicity, one can extract long windows of small defect. The delicate point is to recover the span constraint after passing to a limit.

**Scaled residuals.** Let $`y_{k+1}`$ be the minimum-norm point of the affine hull of the available residuals $`r_k,\ldots,r_{k-m}`$. Then $`y_1=r_0`$ and $`r_{k+1}=Wy_{k+1}`$. Put $`A=W/w`$ and $`v_k=w^{1-k}y_k`$ for $`k\ge 1`$. Projection onto the affine hull gives $`\langle y_{k+1},r_{k-j}\rangle=\|y_{k+1}\|^2`$. Thus

```math
\langle v_{k+1},Av_{k-j}\rangle=w^j\|v_{k+1}\|^2
\quad(0\le j\le m,\ k-j\ge 1).
```

Also $`v_{k+1}`$ belongs to the span of $`Av_k,\ldots,Av_{k-m}`$ for $`k\ge m+1`$.

On any segment $`\ell,\ldots,N`$ let $`Q`$ be block tridiagonal with diagonal $`2I`$, lower diagonal $`-A`$ and upper diagonal $`-A^\top`$. Its symbol $`2I-e^{i\theta}A-e^{-i\theta}A^\top`$ lies between $`0`$ and $`4I`$ since $`w(A)=1`$, so $`0\preceq Q\preceq 4I`$ by Fourier integration. For our stacked vector $`v`$, the identity at $`j=0`$ gives $`v^\top Qv=2\|v_\ell\|^2`$. Taking the interior rows in $`\|Qv\|^2\le 4v^\top Qv`$ and sending $`N\to\infty`$ yields

```math
e_k=2v_k-Av_{k-1}-A^\top v_{k+1},\qquad
\sum_{k>\ell}\|e_k\|^2\le 8\|v_\ell\|^2 .
```

**Extracting a limiting run.** We claim $`E_\ell=\sum_{k\ge\ell}\|v_k\|^2\le H\|v_\ell\|^2`$ uniformly over runs and tails. Otherwise for each integer $`D\ge 2`$ some run contains a $`k\ge 2`$ with $`v_k\ne 0`$ and

```math
\sum_{j=0}^D\|e_{k+j}\|^2\le D^{-2}\|v_k\|^2 .
```

Indeed, failure to find such a window would give the claimed bound with $`H=1+8D^2(D+1)`$ by summing over $`k>\ell`$.

Since $`\langle e_s,v_s\rangle=\|v_s\|^2-\|v_{s+1}\|^2`$, successive norms differ by at most $`\|e_s\|`$. The norms of $`x_i^{(D)}=v_{k+i}/\|v_k\|`$ for $`0\le i\le D+1`$ therefore differ from one by at most $`\sqrt{D+1}/D`$. By a diagonal subsequence we obtain unit vectors $`x_i`$ for all $`i\ge 0`$ satisfying

```math
\begin{aligned}
A^\top x_{i+1}&=2x_i-Ax_{i-1} &&(i\ge 1),\\
\langle x_{i+1},Ax_{i-j}\rangle&=w^j &&(0\le j\le m,\ i\ge j).
\end{aligned}
```

We have yet to justify passing the span condition to the limit.

**Window Gram matrices.** Write $`g(i,j)=\langle x_i,x_j\rangle`$ and $`\beta(i,j)=\langle x_i,Ax_j\rangle`$. The first identity gives $`\beta(i,j)=2g(i-1,j)-\beta(j,i-2)`$ for $`i\ge 2`$. For $`1\le d\le m`$ and $`b\ge 2`$, using it twice gives

```math
w^d=\beta(b+d+1,b)=2g(b+d,b)-2g(b-1,b+d-1)+w^d.
```

Thus $`g(b+d,b)=\gamma_d`$ is independent of $`b\ge 1`$.

Set $`z=\sum_{s=1}^N e^{is\theta}x_s`$, $`a=\|z\|^2`$, $`c=e^{i\theta}z^*Az`$, with integrals taken in normalized circle measure. Then $`|c|\le a`$, $`\int a=N`$ and $`\int(a-\Re c)=1`$. Hence

```math
\int|a-c|\le\left(2\int a\int(a-\Re c)\right)^{1/2}=\sqrt{2N}.
```

Integrating against $`e^{id\theta}`$ gives $`|(N-d)\gamma_d-(N-d-1)w^d|\le\sqrt{2N}`$ for $`N>d+1`$. Thus $`\gamma_d=w^d`$.

**Recovering the span.** For fixed $`s\ge m+2`$ form $`X=[x_{s+1},\ldots,x_{s+1-m}]`$ and $`Y=[x_s,\ldots,x_{s-m}]`$. Then

```math
X^\top AY=X^\top X=G=(w^{|i-j|})_{i,j=0}^m .
```

For $`i\le j`$ the first equality follows from the limiting projection identity. For $`i>j`$ use $`\beta(s+1-i,s-j)=2g(s-i,s-j)-\beta(s-j,s-1-i)=w^{i-j}`$. The matrix $`G`$ is positive definite by successive differencing with coefficient $`w`$, giving diagonal $`1,1-w^2,\ldots,1-w^2`$ by congruence.

Before taking the limit we have $`x_{s+1}^{(D)}=AY_D c_D`$ for the analogous matrices. Since $`X_D^\top AY_D\to G`$, eventually

```math
c_D=(X_D^\top AY_D)^{-1} X_D^\top x_{s+1}^{(D)}
\longrightarrow G^{-1}G f_0=f_0,
```

where $`f_0`$ is the first coordinate vector. Hence $`x_{s+1}=Ax_s`$ for all $`s\ge m+2`$. This contradicts $`\rho(A) < 1`$ and unit norms.

The tail bound follows. Enlarging $`H`$ to exceed one, we get $`E_{\ell+1}\le(1-1/H)E_\ell`$. Returning to $`r_k=w^{k-1}Wv_k`$ gives the claimed estimate with $`\eta=w\sqrt{1-1/H}`$.

# FR-23 — Sharp strip width for strong two-window recovery

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Phase retrieval  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Proper subgroups in composite orders complicate support arguments in both Fourier domains. The exact boundary would determine when one of two individual measurements is always informative enough.

## Problem statement

For composite $`d`$, set

```math
V_g f(a,b)=\sum_{j\in\mathbb Z_d} f_j\bar g_{j-a}\exp(-2\pi i bj/d)
```

for $`f,g\in\mathbb C^d`$. Suppose $`V_g g`$ has support exactly $`\{-m,\ldots,m\}\times\mathbb Z_d`$ with $`0\le m\le\lfloor d/2\rfloor`$. Determine the sharp threshold in $`m`$ guaranteeing, for every such $`g`$ and every signal $`f`$, that at least one of $`|V_g f|`$ and $`|V_{\hat g} f|`$ by itself determines $`f`$ up to global phase. Here $`\hat g`$ is the discrete Fourier transform.

## Relevance

This quantifies the freedom to choose time- or frequency-domain reconstruction without pooling measurements.

## References and status check

Bartusel (2026), Remarks 2.7 and Cor. 2.8, composite-order remainder. [arXiv 2605.31507](https://arxiv.org/abs/2605.31507).

The author gives $`m>(d-1)/3`$ as sufficient generally and the sharp $`m>(d-1)/4`$ criterion at prime orders.

## Solution claim — 2026-12-31

[Issue #542](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/542) by `magna2645` reports the following result and discloses AI assistance.

The least sufficient width is $`\lfloor d/4\rfloor+1`$. In particular, equality $`4m=d`$ fails. Each signal must be recoverable from one of the two measurements alone, and the choice may depend on the signal.

**Support graphs.** Put $`\omega=e^{-2\pi i/d}`$ and use the unitary Fourier transform. Summation in $`b`$ first gives

```math
\frac1d\sum_{a,b}|V_g f(a,b)|^2\omega^{pa-bt}
=V_f f(t,p)\overline{V_g g(t,p)} .
```

By inversion and the exact support hypothesis, the data are equivalent to the products $`f_j\bar f_{j-t}`$ at cyclic distances at most $`m`$. Thus for nonzero $`f`$, recovery is equivalent to connectivity of its support graph, joining points at cyclic distance at most $`m`$. Indeed, the moduli are known and precisely one phase per component is free. Zero is unique. Since $`V_{\hat g}\hat f(a,b)=\omega^{ab}V_g f(-b,a)`$, the second test uses the graph of the inverse transform of $`f`$, a reflection of that of $`\hat f`$.

**Why two disconnected graphs force $`4m\le d`$.** Suppose $`4m>d`$ and both graphs are disconnected. Each support has at least two distinct gaps containing at least $`m`$ consecutive zeros each, since at most one such gap would leave a connecting path. Translate $`f`$ cyclically to put one gap at the end. This preserves Fourier support. Using the other gap, write

```math
P(z)=\sum_{j=0}^{d-1}f_jz^j=A(z)+z^{a+m}B(z),\qquad
\deg A < a,\quad \deg P\le d-m-1,
```

with $`A,B`$ both nonzero. The two frequency gaps start, say, at $`c,e`$ modulo $`d`$. As $`P(\omega^j)=\sqrt d\,\hat f_j`$, we have

```math
P(z)=Q(z)\prod_{\lambda\in\{c,e\}}\prod_{j=0}^{m-1}(z-\omega^{\lambda+j}),\qquad
\deg Q\le d-3m-1 .
```

A negative degree bound is already impossible. Cancelling the common interior roots after rotating the argument gives $`U(z)P(\omega z)=V(z)P(z)`$ with

```math
\begin{aligned}
U(z)&=Q(z)\prod_{\lambda\in\{c,e\}}(z-\omega^{\lambda+m-1}),\\
V(z)&=\omega^{2m}Q(\omega z)\prod_{\lambda\in\{c,e\}}(z-\omega^{\lambda-1}).
\end{aligned}
```

Both degrees are at most $`d-3m+1\le m`$. Keeping just the terms of degree below $`a+m`$ therefore gives $`U(z)A(\omega z)=V(z)A(z)`$. So $`A/P`$ is invariant under $`z\mapsto\omega z`$. At a generic nonzero $`z_0`$ put $`C=A(z_0)/P(z_0)`$. Then $`A-CP`$ has degree below $`d`$ and vanishes on the entire orbit of $`d`$ points. This contradicts the two nonzero separated coefficient blocks.

**Sharpness.** For $`m>0`$ and $`4m\le d`$ put $`S=\{0\}\cup\{m+1,\ldots,d-m-1\}`$. Seek $`f`$ and $`\hat f`$ both supported in $`S`$, with both origin values nonzero.

* If $`d>4m`$, the solution space of the support constraints has dimension at least $`d-4m`$. Imposing $`f_0=0`$ leaves $`d-2m-1`$ consecutive coordinates with $`2m`$ independent Fourier conditions by Vandermonde, so the resulting dimension is $`d-4m-1`$. The same holds for $`\hat f_0=0`$ by inversion. Avoid these two proper subspaces.
* If $`d=4m`$, the even signals supported in $`S`$ have dimension $`m+1`$ (two fixed points and $`m-1`$ pairs). Their transforms are even, so just $`m`$ equations $`\hat f_1=\cdots=\hat f_m=0`$ suffice. A nonzero solution cannot have $`f_0=0`$, since $`2m`$ distinct Fourier zeros would kill the remaining $`2m-1`$ consecutive coefficients by Vandermonde. The inverse argument excludes $`\hat f_0=0`$.

In either case neither support can consist of the origin alone, since its transform would have no zeros. The origin is isolated in both graphs. For $`m=0`$ a generic signal has both supports full and neither graph connected. Finally windows with the specified strip do exist. Generic complex entries on $`\{0,\ldots,m\}`$ suffice because each required ambiguity value is a nonzero polynomial in the entries and their conjugates, and all values outside the strip vanish identically.

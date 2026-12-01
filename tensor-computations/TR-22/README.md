# TR-22 — Discreteness from below of asymptotic tensor rank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved

**Last checked:** 2026-11-29

**Rating rationale:** Finiteness would impose a general structural restriction on computational costs defined through arbitrarily large tensor powers, beyond known one-sided discreteness. This foundational constraint matters to the tensor-complexity community.

## Problem statement

For a complex tensor $`T\in V_1\otimes\cdots\otimes V_k`$, let $`R(T)`$ be the smallest number of decomposable tensors whose sum is $`T`$, with $`R(0)=0`$. The Kronecker power $`T^{\boxtimes m}`$ groups corresponding factors and lies in $`V_1^{\otimes m}\otimes\cdots\otimes V_k^{\otimes m}`$. Define

```math
\widetilde R(T)=\lim_{m\to\infty}R(T^{\boxtimes m})^{1/m}.
```

For every fixed order $`k\geq3`$ and fixed positive dimensions $`d_1,\ldots,d_k`$, is

```math
\{\widetilde R(T):T\in\mathbb C^{d_1}\otimes\cdots\otimes\mathbb C^{d_k}\}
```

a finite set?

Equivalently, in each fixed format, must every convergent sequence of attainable asymptotic ranks eventually be constant? The equivalence uses the already established closedness and discreteness from above. This asks for discreteness from below as posed in §5 of the source, in its explicitly discussed fixed-format form. There is no requirement that the finitely many values be integers, or that an algorithm compute them.

## Why it matters

Asymptotic rank controls the exponential cost of repeated multilinear computations. Finiteness would constrain how many distinct asymptotic computational costs can occur within one finite tensor space. It is weaker than the corresponding full asymptotic-rank conjecture and is different from the catalog's conjecture restricted to tight tensors.

## References and status check

1. M. Christandl, K. Hoeberechts, H. Nieuwboer, P. Vrana, and J. Zuiddam, *Asymptotic tensor rank is characterized by polynomials*, [arXiv:2411.15789v2](https://arxiv.org/pdf/2411.15789v2), §5 first bullet, p.17; Corollary 4.8 supplies the fixed-format formulation.
2. The same authors, [STOC 2025 paper](https://ir.cwi.nl/pub/36100/36100.pdf), pp.750–755, especially p.753, discussion of discreteness from below.
3. J. Zuiddam, [November 2025 research slides](https://staff.fnwi.uva.nl/j.zuiddam/talks/simons-14nov-2025.pdf), slide headed “Open problems,” repeats the question.

### Status check — 2026-09-10

Checked the June 2026 arXiv revision, §5 first bullet and Corollary 4.8, the STOC 2025 discussion, and targeted discreteness-from-below searches. These primary sources retain the fixed-format finiteness question. Discreteness results for finite coefficient sets do not establish it for arbitrary complex tensors, and established closedness and discreteness from above do not exclude accumulation from below. No full resolution was located in this bounded check. The separately posed irreducibility question would imply finiteness; no converse is asserted.

### Literature update — 2026-11-27

Liu's Corollary 3.4 determines the asymptotic rank of any three-tensor with
flattening ranks $`D,r_2,r_3`$ when $`D\ge2`$ and, for some $`u\in[0,1]`$,

```math
r_2\le D^{g(1-u)},\qquad r_3\le D^{g(u)},\qquad
g(u)=\sqrt{u^3(4-3u)}.
```

The first flattening gives the lower bound $`D`$. At $`u=1/2`$, both of
the smaller ranks may be as large as $`D^{\sqrt5/4}`$. In that case the
triangle in Theorem 3.1 has side lengths $`1,\sqrt5/4,\sqrt5/4`$ in units
of $`\log D`$. Its base midpoint gives the rectangular matrix multiplication
exponent $`\omega(1/4,1/2,1/2)=1`$.
[Liu, *A uniform exponent bound for asymptotic tensor rank*, Theorem 3.1 and Corollary 3.4](https://hexagonmath.org/pdf/2611.00972v1).

This yields the single value $`D`$ on the full first-flattening-rank locus
in every format $`D\times\lfloor D^t\rfloor\times\lfloor D^t\rfloor`$ for
fixed $`1/2< t\le\sqrt5/4`$ and sufficiently large $`D`$. In these formats the
generic border rank exceeds $`D`$ by the secant dimension bound. For example,
in format $`64\times10\times10`$, every tensor with first flattening rank
64 has asymptotic rank 64 and the generic border rank is at least 79.
At $`u=1/3`$, the exponents are $`g(2/3)=4/(3\sqrt3)>3/4`$ and
$`g(1/3)=1/3`$. For every integer $`m\ge1`$, this gives asymptotic rank
$`D=2^{12m}`$ throughout the full first-flattening-rank locus in the
asymmetric format $`D\times 2^{9m}\times 2^{4m}`$. Its generic border
rank again exceeds $`D`$ because the product of the smaller dimensions
exceeds the sum of the three dimensions minus two.
Finiteness across all tensors of a fixed format still requires controlling
the other flattening-rank strata.

Vrana and Zuiddam prove that the spectral values of a *fixed* complex tensor
form the interval from its asymptotic subrank to its asymptotic rank. The
question here asks how many different upper endpoints occur as the tensor
varies within a fixed format. [Vrana–Zuiddam, *The asymptotic spectrum of tensors is connected*](https://arxiv.org/abs/2611.34664v1).

### Exact spectrum for matrix-pencil formats — 2026-11-28

For every $`1\le b\le c`$, the attainable asymptotic ranks in
$`\mathbb C^2\otimes\mathbb C^b\otimes\mathbb C^c`$ are exactly
$`\{0,1,\ldots,\min(c,2b)\}`$. This covers the entire format, including
tensors with deficient flattening ranks.

For a nonzero tensor $`T`$, let $`d`$ be the maximum of the second and third
flattening ranks. Restricting both factors to their supporting subspaces
and then embedding in $`\mathbb C^d`$ preserves rank under every Kronecker
power. The inclusions have linear left inverses, so the changes preserve
rank in both directions. A generic tensor in $`\mathbb C^2\otimes \mathbb C^d\otimes\mathbb C^d`$ has slices $`A,B`$ where $`A`$ is invertible
and $`A^{-1}B`$ has distinct eigenvalues. Multiplying both slices on the
left by $`A^{-1}`$ and then conjugating simultaneously gives $`I`$ and a
diagonal matrix. The tensor of the resulting pencil is a sum of $`d`$
pure tensors. The conditions on $`A,B`$ define a nonempty Zariski open set,
so every tensor in the square pencil format has border rank at most $`d`$.
Bini's inequality bounds asymptotic rank above by border rank. The second
or third flattening of $`T`$ has rank $`d`$, which is a lower bound on
asymptotic rank because flattening rank is multiplicative under Kronecker
powers. Hence $`\widetilde R(T)=d`$. [Bini's inequality as stated in Alman–Li, §1](https://arxiv.org/html/2605.21738v1#S1).

The third flattening rank is at most $`\min(c,2b)`$ and the second is at
most $`b\le\min(c,2b)`$. For each $`1\le r\le\min(c,2b)`$, choose $`r`$
distinct standard basis vectors $`f_1,\ldots,f_r`$ of
$`\mathbb C^2\otimes\mathbb C^b`$ and take
$`T=\sum_{j=1}^r f_j\otimes e_j`$, where the $`e_j`$ are distinct standard
basis vectors in the third factor. Its third flattening has rank $`r`$.
Its second flattening has rank at most $`r`$ because this is a sum of
$`r`$ pure tensors. This gives every positive value in the claimed
spectrum, and the zero tensor gives zero. Permuting factors and inserting
one-dimensional factors preserves these conclusions. General
fixed-format finiteness beyond such families remains open.

### Literature update — 2026-11-29

Alman, Michałek and Vassilevska Williams's Theorem 1.1 bounds the universal
asymptotic-rank exponent of cubic three-tensors between $`2/\sqrt3`$ and
$`10161/8503`$ over every field. Corollary 11.2 gives
$`\widetilde R(T)\le d^{10161/8503}`$ for any nonzero three-tensor with
largest flattening rank $`d`$. The reported upper bound uses an exact
finite computation as part of its proof. The theorem bounds the possible
values in each format without controlling how many distinct values occur.
[Alman–Michałek–Vassilevska Williams, Theorem 1.1 and §11](https://hexagonmath.org/pdf/2611.01211v1).

The universal irreducibility assertion discussed in the September status
check has since been resolved negatively in [TR-23](../TR-23/README.md).
Zhu, Chen and Nie's Theorem 1.1 exhibits a reducible sublevel in the
complex order-four format $`(3,3,3,2)`$. This leaves fixed-format finiteness
and the order-three irreducibility question open.

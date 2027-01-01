# AC-14 — Seventeen or eighteen general products for a block Gram matrix?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Fast matrix products  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A putative saving has to satisfy all the coupled off-diagonal block identities exactly. The remaining one-product gap matters because the base case recurs in every level of a fast Gram algorithm.

## Problem statement

Partition $`A`$ into $`4\times4`$ equal rectangular blocks. Compute $`AA^T`$ by real linear recombination of products $`LM^T`$ and their transposes, where $`L,M`$ are real linear combinations of input blocks. Allow any number of Gram products $`LL^T`$. Can 17 general products suffice exactly for all block shapes?

## Relevance

One more product saved would improve a primitive in least squares, covariance computation and optimization.

**Possible first step.** Normalize a rank-four coefficient to two standard skew blocks, as in the lower-bound proof. Search the reduced identity for the other sixteen products.

## References and status check

Yang & Jang (2026), v2, Definition 2.1, p. 8 and Corollary B.5. [*A Faster Algorithm and a Lower Bound for Computing Gram Matrices*](https://arxiv.org/abs/2612.24224).

Gram-18 uses eighteen general and fourteen Gram products. The lower bound is seventeen. By Corollary B.5, attaining it requires a rank-four skew-symmetric coefficient $`C_t`$ in the off-diagonal output identity (5).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A transversality test for seventeen products

There is a necessary transversality condition for equality in the lower bound of [Yang and Jang, Appendix B.1](https://arxiv.org/abs/2612.24224). Write $`K_{ij}=E_{ij}-E_{ji}`$ and normalize a rank-four output coefficient to $`C_1=K_{12}+K_{34}`$ in their skew identity

```math
\sum_{i< j}K_{ij}\otimes(K_{ij}\otimes I_4)
=\sum_{t=1}^{17}C_t\otimes D_t,\qquad D_t=u_tv_t^T-v_tu_t^T.
```

Set $`z(C)=(c_{12}-c_{34},c_{13}+c_{24},c_{14}-c_{23})`$ and $`z_t=z(C_t)`$. Form $`F=[J_1\ J_2\ J_3]`$ from the same three signed combinations of $`K_{ij}\otimes I_4`$. Multiplication gives $`FF^T=3I`$ and

```math
F^TF-I=\sum_{t=2}^{17}[z_t]_\times\otimes D_t,
\qquad [z]_\times x=z\times x .
```

The left side has 32 negative and 16 positive eigenvalues. Each summand contributes at most two negative eigenvalues, so all $`z_t`$ are nonzero and $`E_t=\mathrm{im}(D_t)`$ are planes for $`t\ge2`$. In fact, with $`P_t=z_t^\perp`$, select independently either a line in $`P_t`$ tensored with $`E_t`$ or $`P_t`$ tensored with a line in $`E_t`$. The sixteen resulting planes form a direct sum. On the orthogonal complement of each selected plane the corresponding quadratic form vanishes, since its projection onto $`P_t\otimes E_t`$ has one factor confined to a line. The common complement is thus totally isotropic and has dimension at most 16. In particular, any two $`E_t`$ intersect trivially, since their two $`P_t`$ share a line. Existence of a scheme meeting these constraints remains open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [AC-14 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

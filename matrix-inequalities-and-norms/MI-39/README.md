# MI-39 — The equal-weight Ruskai–Audenaert decomposition

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Positive matrices  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The equal weights and identical marginal constraint obstruct ordinary rank reduction by convex interpolation. This affects structured matrix decompositions and the representation of quantum channels.

## Problem statement

Given $`P\succeq0`$ on $`\mathbb C^m\otimes\mathbb C^n`$ with $`\mathrm{Tr}_2 P=I_m`$, is $`P`$ always the average of $`n`$ positive semidefinite matrices of rank at most $`m`$, each with second partial trace $`I_m`$?

## Relevance

This asks for a rank-optimal low-rank decomposition preserving a matrix-valued marginal in every summand.

## References and status check

Kumar and Wolf (2026), Conjecture 1, strong form. [*The Ruskai-Audenaert conjecture & equipartitions of positive operators*](https://arxiv.org/abs/2607.23066).

The strong version holds for $`m=2`$ and several structured classes. The authors obtain the unequal-weight version for $`m=n=3`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Equal-weight decompositions with a fixed marginal

Let $`r=\mathrm{rank}(P)`$ and let $`k`$ be the real rank of the partial trace on Hermitian matrices supported on $`\mathrm{ran}(P)`$. In addition to the known cases in [Kumar and Wolf](https://arxiv.org/abs/2607.23066), the note proposes sufficient conditions $`r^2\le m^2+2mn`$, or $`n\ge6(r-m)`$, or $`n`$ a power of two with $`n\ge r-m+1`$. Its main geometric step for a prime number $`q`$ of summands is to equalize one ordered eigenvalue on an exposed face of dimension at most $`q-1`$ by cyclic equivariance. Supported Hermitian variations on this face then give

```math
\sum_{i=1}^q r_i^2\le r^2+(q-1)(k+1)
```

for the summand ranks $`r_i`$. Indeed the sum constraint costs at most $`r^2`$ dimensions and the first $`q-1`$ marginal constraints at most $`(q-1)k`$. Equalizing the eigenvalue immediately after the resulting root-mean-square bound forces it to vanish in every summand. The topological face argument and the extension to prescribed composite counts are detailed in the note.

A separate argument handles $`k\le2m`$, recovering $`m=2`$. Factor $`P=BB^*`$ with $`mn`$ columns and put $`T(E)=\mathrm{Tr}_2(BEB^*)`$. Minimize $`\sum_i\|T(E_i)\|_F^2`$ over orthogonal resolutions into $`n`$ rank-$`m`$ projections. If two images differ, write $`u=T(E-F)`$, $`L=T^*u`$. Stationarity under rotations within $`E+F`$ gives $`ELF=0`$. Order the eigenvalues $`a_i,b_j`$ of the respective compressions of $`L`$ increasingly. Since $`\sum_i(a_i-b_i)=\|u\|_F^2>0`$, some $`a_l>b_l`$ and at least $`l(m-l+1)\ge m`$ pairs satisfy $`a_i>b_j`$.

Rotate using an off-diagonal skew-Hermitian generator with complex block $`Z`$ supported on those pairs. Its $`2m`$ or more real parameters map under $`T(\dot E)`$ into $`u^\perp`$ in the image of $`T`$, of dimension at most $`k-1`$. Choose a nonzero direction with $`T(\dot E)=0`$. Then the second derivative of $`\|T(E-F)\|_F^2`$ is $`8\sum_{ij}(b_j-a_i)|Z_{ij}|^2<0`$, impossible at a minimum. Thus all images agree and $`nBE_iB^*`$ give the desired summands.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-39 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

# MD-08 — Is the optimal complementarity handicap hard to approximate?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A hardness reduction must survive optimization over every positive row scaling. The result would delimit what equilibration can achieve for path-following methods in complementarity problems.

## Problem statement

Let $`h(M)`$ be the least $`\kappa\ge0`$ such that $`x^TMx+4\kappa\sum_i\max(0,x_i(Mx)_i)\ge0`$ for all real $`x`$. On rational matrices with finite $`h(M)`$ set $`h_*=\inf_{D>0\ \mathrm{diagonal}}h(DM)`$. Is there a fixed $`c>1`$ for which distinguishing $`1+h_*\le t`$ from $`1+h_*\ge ct`$ for rational $`t\ge1`$ is NP-hard?

## Relevance

This asks whether one can estimate the best effect of diagonal preconditioning before solving a complementarity system.

## References and status check

E.-Nagy and Végh (2026), Definition 1.1 and §7, editorial gap formulation. [*Handicap reduction for linear complementarity problems*](https://arxiv.org/abs/2605.10701).

**Editorial formulation.** Hardness is known for the unscaled parameter. A family with exponential original handicap has optimized infimum zero, so that reduction needs more work.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A gap that survives every positive diagonal scaling

The note proposes hardness for any fixed integer gap $`C\ge2`$, taking the large-handicap side as the yes case. Its starting point is the parameter of [E.-Nagy and Végh, §7](https://arxiv.org/abs/2605.10701), with the unscaled case discussed by [Ma, Végh and Vladu, §7.2](https://arxiv.org/abs/2611.07815). Reduce a 3-SAT clause $`(a,b,c)`$ to not-all-equal clauses $`(a,b,u)`$ and $`(\neg u,c,f)`$ with fresh $`u`$ and shared $`f`$. Complementing all values allows $`f=0`$. For $`v`$ variables and $`w`$ resulting clauses, join each literal to its negation and add one triangle per clause, retaining multiplicities and discarding loops. A cut reaches $`T=v+2w`$ exactly for a satisfying assignment.

Let $`L`$ be the Laplacian, $`d=2v+1`$, $`t=64T^2d^8`$, $`\delta=1/(192d(4Ct)^3)`$ and

```math
B=\mathrm{diag}(L/(T+\delta),-1),\qquad
M=\begin{pmatrix}I_d&B\\\mathbf1\mathbf1^T&I_d\end{pmatrix}.
```

For $`a,b\in[0,1]^d`$, vertex maximization and Cauchy–Schwarz give $`1-a^TBb\ge\Delta=1-\mathrm{MaxCut}/(T+\delta)>0`$. This also proves positivity of all principal minors by Schur complementation. Write $`z=(x,y)`$, $`p_i=z_i(Mz)_i`$, $`R^2=\sum_i(p_i)_+`$ and $`s=\mathbf1^Tx`$. Each coordinate lies within $`R`$ of the segment from zero to $`-(By)_i`$ or to $`-s`$, respectively. Hence $`x=-\mathrm{diag}(a)By+u`$, $`y=-bs+w'`$ with errors bounded entrywise by $`R`$. Substitution gives $`|s|\le(d+d^2)R/\Delta`$, proving finite handicap. When no cut reaches $`T`$, $`\Delta\ge1/T`$ gives $`\|z\|_\infty\le4Td^3R`$, so $`\sum_i(-p_i)_+\le tR^2`$ and $`1+h_*\le t`$.

For a positive scaling with weights $`d_i`$, put $`\gamma=1+4h(DM)`$. Denote the extra upper and lower indices by $`o,e`$. Testing just $`(z_o,z_e)=(1/2,1)`$ and then $`(z_o,z_j)=(1,-1/2)`$ for each ordinary lower $`j`$ gives $`d_o\le6\gamma d_e`$ and $`d_j\le24\gamma^2d_e`$. For a size-$`T`$ cut $`S`$ take $`x_o=0`$, $`x_i=\mathbf1_S(i)(L\mathbf1_S)_i/(T+\delta)`$, $`y_e=-1/2`$, $`y_j=-\mathbf1_S(j)`$. All upper products vanish, the only positive products are $`\delta/(T+\delta)`$ on $`S`$ in the lower block, and $`-p_e\ge1/8`$. Thus $`d_e/8\le24\gamma^3d\delta d_e`$, forcing $`\gamma\ge4Ct`$ for every scaling. This gap argument requires no attaining minimizer.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-08 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

# RA-63 — Complex symmetric completion with diagonal observations

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

The [supporting argument from RA-62](#supporting-argument-from-ra-62) in the same submission is included below.

**Question.** Fix $`d\ge2`$, $`n\ge d+1`$ and a symmetric observation pattern, allowing diagonal entries. After any one index is deleted, assume the Jacobian of the observed entries of $`P^\top P`$ at generic $`P\in\mathbb C^{d\times(n-1)}`$ has the full generic rank of the complete Gram map. Is every generic $`P^\top P`$ on all $`n`$ indices then uniquely determined among complex symmetric matrices of rank at most $`d`$?

**Source.** Garamvölgyi et al. (2025), §8.4, extension of Lemma 1.5(a). [*Sufficient conditions for bipartite rigidity, symmetric completability and hyperconnectivity of graphs*](https://arxiv.org/abs/2511.00298).

## Proposed solution

**Proof.** Apply the two-form argument in RA-62 with $`r=d`$, $`\tau=1`$ and $`J=I_d`$. The differential of a diagonal observation is $`2p_i^\top\dot p_i`$, so each loop contributes exactly the constraint used there. Every complex symmetric matrix of rank $`s\le d`$ is congruent to $`\mathrm{diag}(I_s,0)`$ and hence has a transpose factorization with $`d`$ rows. The argument covers every such competitor, including those initially allowed to have lower rank. It gives $`Q=BP`$ with $`B^\top B=I_d`$ and therefore $`Q^\top Q=P^\top P`$.

## Supporting argument from RA-62

**Proof for two bilinear forms.** Work over $`\mathbb C`$. For alternating matrices set $`r=2d`$, $`\tau=-1`$ and take the standard nonsingular alternating matrix $`J`$. For use in RA-63 we also treat $`r=d\ge2`$, $`\tau=1`$, $`J=I_r`$, allowing loops in that case. Write $`P=(p_1,\ldots,p_n)`$ with entries algebraically independent over $`\mathbb Q`$. Observations are the specified entries of $`P^\top JP`$.

**Infinitesimal motions.** In coordinates $`z_i=J^\top\dot p_i`$ the kernel equations are

```math
 p_j^\top z_i+\tau p_i^\top z_j=0.
```

For the complete pattern on $`N\ge r`$ vertices, the solutions are $`z_i=A p_i`$ with $`A+\tau A^\top=0`$. Indeed, define $`A`$ using any basis of $`r`$ columns. Their pairwise equations give the identity for $`A`$, and equations against the basis determine every other $`z_i`$. The complete rank is

```math
 R(N,r)=rN-r(r-\tau)/2.
```

If $`n=r+1`$, deletion leaves exactly $`r`$ vertices where all independent entries must be observed to attain this rank. Every entry occurs in some deletion, so assume $`n\ge r+2`$. In each deletion every vertex has at least $`r`$ incident constraints, counting a loop once. Otherwise a nonzero motion supported at that vertex would exist, whereas the remaining $`n-2`$ columns span. Deleting a neighbor now shows that in the original pattern each vertex has at least $`r+1`$ incident constraints, hence at least $`r`$ distinct other neighbors. The original kernel also consists only of complete motions. Subtract the complete motion supplied by one deletion and use the spanning neighbors at the omitted vertex.

**What a deletion determines.** Let $`M`$ be any competing completion, $`M^\top=\tau M`$, of rank at most $`r`$. For each $`i`$ let $`K_i`$ be the algebraic closure in $`\mathbb C`$ of the field generated over $`\mathbb Q`$ by all columns except $`p_i`$. Then

```math
 \mathrm{rank}\, M_{-i,-i}=r,\qquad M_{-i,-i}\in K_i^{(n-1)\times(n-1)}.
```

Indeed, the observed entries after deletion have transcendence degree $`R(n-1,r)`$ by the characteristic-zero Jacobian criterion. A matrix of the same symmetry and rank $`s`$ on $`N`$ indices has transcendence degree at most $`R(N,s)`$. Choose a nonsingular principal block of size $`s`$ by selecting a coordinate basis modulo the radical. This block and the adjacent rectangle determine the remaining block by a Schur complement. The count is strictly increasing up to $`r`$ for $`N=n-1>r`$. The observed entries therefore force rank $`r`$ and all other entries of the deletion are algebraic over the observations.

Factor $`M=Q^\top JQ`$ by congruence, with columns $`q_j`$. For the non-loop neighbors $`S`$ of $`i`$, the column space of $`M_{S,-i}`$ equals that of $`Q_S^\top`$ since $`Q_{-i}`$ has full row rank. This space is defined over $`K_i`$ and contains $`P_S^\top Jp_i`$. Applying its defining linear equations and using independence of $`p_i`$ over $`K_i`$ shows it contains every column of $`P_S^\top J`$. Both spaces consequently have dimension $`r`$ and there is an invertible $`B_i`$ such that $`q_j=B_i p_j`$ for $`j\in S`$.

If $`i`$ has a loop in the symmetric case, the cross observations give $`B_i^\top q_i=p_i`$. Also $`B_i^\top B_i`$ is defined over $`K_i`$ by restricting $`M_{S,S}`$ to a basis of neighbors. The loop gives

```math
 p_i^\top\big((B_i^\top B_i)^{-1}-I\big)p_i=0.
```

This is a polynomial identity, so $`B_i^\top B_i=I`$ and $`q_i=B_i p_i`$ as well.

**Agreement of the local maps.** Fix a row $`f`$ of $`Q`$ and let $`\ell_i^\top`$ be the corresponding row of $`B_i`$. Thus $`f_j=\ell_i^\top p_j`$ on every observed pair, in either order. For every vector $`a`$ the assignment

```math
 z_i=f_i a-\tau\ell_i(p_i^\top a)
```

satisfies the kernel equations by substitution. It must preserve every linear dependence among the $`p_i`$. Write $`p_v=\sum_{h=1}^r c_{hv}p_h`$ for $`v>r`$, and put $`D_v=f_v-\sum_h c_{hv}f_h`$. Applying the same dependence to $`z`$ for all $`a`$ gives

```math
 D_v I=\tau\sum_h c_{hv}(\ell_v-\ell_h)p_h^\top.
```

For the dual basis $`b_j`$ this yields $`\ell_v-\ell_j=\tau D_v b_j/c_{jv}`$ since all coefficients are nonzero. For distinct $`v,w>r`$, the difference $`\ell_v-\ell_w`$ thus belongs to every dual basis line. It vanishes since $`r\ge2`$. It follows that $`D_v c_{jw}=D_w c_{jv}`$ for all $`j`$. The coefficient vectors are not proportional, so both residuals vanish. There are at least two indices beyond the basis. Applying the argument to all rows gives $`Q=BP`$ for a single matrix $`B`$. The form $`B^\top JB-J`$ vanishes on each observed pair. Every vertex has spanning neighbors, and the vertex vectors span, so this form is zero.

Finally, the set of rank-$`r`$ matrices admitting a different completion is constructible by projection. If dense, it contains an open set whose inverse image under the dominant Gram parametrization contains a point with algebraically independent coordinates, contradicting the proof. The generic real alternating statement follows since the rank tests are polynomial and real alternating matrices of rank $`r`$ are Zariski dense by the same parametrization.

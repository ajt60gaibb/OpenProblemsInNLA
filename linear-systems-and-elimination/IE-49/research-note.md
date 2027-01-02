# IE-49 — Columnwise backward error after block Arnoldi breakdown

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For nonsingular $`A`$ and full-rank $`B`$, can block GMRES with block modified Gram–Schmidt, Householder intrablock QR and stable reduced least squares attain $`O(u)`$ normwise backward error for every right-hand side, up to polynomial dimension factors, despite early numerical rank loss in the block basis? Specify the breakdown policy and admissible conditioning, or exhibit failure under those conditions. Here $`u`$ denotes the unit roundoff.

**Source.** Buttari et al., §6, block GMRES discussion around (6.19). [paper](https://www-pequan.lip6.fr/~tmary/doc/modGMRES.pdf).

## Proposed solution

Yes, if one allows selective reorthogonalization, replacement at breakdown and continuation to a square basis. This gives a worst-case termination bound. It gives no guarantee of early convergence. See also the discussion of block methods in [arXiv:2408.10109](https://arxiv.org/abs/2408.10109).

Start at zero. Assume standard normwise roundoff bounds without overflow or underflow. Write $`\lesssim`$ for an inequality up to a fixed polynomial in $`n`$. Require $`p(n)u\kappa_2(A)`$ sufficiently small for a sufficiently large fixed polynomial $`p`$, including the squares of the dimension factors below. There is no conditioning requirement on $`B`$.

**Two sweeps.** Maintain a block basis $`Q=[Q_1,\ldots,Q_k]`$ whose Gram error is at most $`2\sqrt u`$ entrywise. Let $`\Pi`$ project onto its orthogonal complement. One exact block modified Gram–Schmidt sweep has residual operator

```math
P=(I-Q_k Q_k^*)\cdots(I-Q_1 Q_1^*).
```

Each factor has norm at most one. In the computed sweep each local coefficient and update has additive error $`\lesssim u\|x\|`$ for input $`x`$, since the intermediate norms grow by factors at most $`1+\mathrm{poly}(n)u`$ over at most $`n`$ stages. Thus the output differs from $`Px`$ by $`\lesssim u\|x\|`$, and the same bound holds for the reconstruction error using the computed coefficients.

Replacing $`Q`$ by its polar factor changes it by $`\lesssim\sqrt u`$ and makes the product exactly $`\Pi`$. Telescoping gives $`\|P-\Pi\|\lesssim\sqrt u`$. Since $`P\Pi=\Pi P=\Pi`$, we have $`P^2-\Pi=(P-\Pi)^2`$. Two computed sweeps on the same basis therefore give

```math
\|D(x)-\Pi x\|\lesssim u\|x\|.
```

Sum the coefficients of successive sweeps. No linearity of computed sweeps is needed.

**Policy.** Start with Householder QR of $`B`$, retaining the full width. At a zero reflector input take the identity. Apply $`A`$ to the newest block of width $`s`$, then perform one block sweep against all $`d`$ current columns. If $`d+s\le n`$, take a Householder QR of the residual $`W`$ and accept its thin factor $`Y`$ when the computed $`\|Q^*Y\|_F\le\sqrt u`$. On failure repeat the sweep on the saved pre-QR residual and test the new QR in the same way. Acceptance preserves the entrywise invariant by the $`O(\mathrm{poly}(n)u)`$ errors of the test and QR.

On two failures, or immediately after the first sweep when space is insufficient, process the current pre-QR residual columnwise. For each of the first $`\min(s,n-d)`$ columns $`x`$, include previous additions as singleton blocks and form $`z=D(x),\ v=D(z)`$ on this enlarged basis $`L`$.

* If the computed $`\|v\|>\|z\|/2`$, normalize $`v`$ by one-column Householder QR. Then $`\|L^*v\|\lesssim u\|z\|\lesssim u\|v\|`$.
* Otherwise $`\|v-z\|\lesssim u\|x\|`$ by the two projection estimates, and $`\|v\|\le 2\|z\|/3`$. Discarding $`v`$ costs $`\lesssim u\|x\|`$. Set the diagonal coefficient to zero. Normalize the largest computed $`D(e_i)`$ over the coordinate vectors, without adding its coefficients. This is safe since $`\max_i\|\Pi e_i\|\ge n^{-1/2}`$ for the current nonzero complement.

Both branches give new inner products $`\lesssim u`$, so each step reuses the same invariant. Once the basis is square, keep only the coefficients of $`D(x)`$ for remaining columns. Its residual is $`\lesssim u\|x\|`$. Finally factor the new block by Householder QR and premultiply its upper trapezoidal coefficient matrix by the triangular factor. This factor has bounded inverse since the temporary block has Gram error $`\lesssim u`$. The cross terms remain $`\lesssim u`$. All local coefficients are bounded by polynomial multiples of the input norm.

**Termination.** Process even the last block. The assembled square basis and block Hessenberg matrix obey

```math
AQ=QH+E,\quad \|E\|\lesssim u\|A\|,\qquad
b_j=Qg_j+f_j,\quad \|f_j\|\lesssim u\|b_j\|.
```

Indeed each block relation uses the actual computed input block. The initial QR is columnwise backward stable by summing the errors of applying unitary reflectors to each column separately. Here $`g_j`$ is the zero-padded initial triangular column.

Both $`\|Q\|`$ and $`\|Q^{-1}\|`$ are at most two. Hence $`\|H\|\lesssim\|A\|`$ and $`\sigma_{\min}(H)\ge\sigma_{\min}(A)/8`$ by the conditioning assumption. A backward stable QR solve per right-hand side gives $`\|g_j-Hy_j\|\lesssim u(\|g_j\|+\|H\|\|y_j\|)`$. With $`\widehat x_j=Qy_j+\delta_j`$, we have $`\|\delta_j\|\lesssim u\|y_j\|`$ and $`\|y_j\|\le3\|\widehat x_j\|`$. Substituting in

```math
b_j-A\widehat x_j=Q(g_j-Hy_j)+f_j-Ey_j-A\delta_j
```

gives the required bound $`\lesssim u(\|b_j\|+\|A\|\|\widehat x_j\|)`$ separately for each column.

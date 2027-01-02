# SP-31 — Strong spectral realizations on cycles

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For any real spectrum realized by a real symmetric matrix with off-diagonal support exactly the cycle $`C_n`$, can a realization $`A`$ be chosen so the only symmetric $`X`$ vanishing on the diagonal and edges with $`AX=XA`$ is zero?

**Source.** Laikhuram & Lin (2025), §5, p. 19. [*Inverse eigenvalue problem for discrete Schrödinger operators of a graph*](https://arxiv.org/abs/2506.15430).

## Proposed solution

Every realizable spectrum has a realization with the strong spectral property. The construction below concerns the unrestricted real edge signs in [Laikhuram and Lin, §5](https://arxiv.org/pdf/2506.15430#page=19).

**The double eigenvalues.** A cycle eigenvector is determined by two consecutive entries, so every eigenvalue has multiplicity at most two. Let $`P`$ be the characteristic polynomial of a given realization and $`B\ne0`$ the product of the edge weights. Flipping the sign of one edge gives characteristic polynomial $`P+4B`$. Indeed, only the two oriented full cycles in the determinant expansion change sign, and each originally contributes $`-B`$.

Both polynomials are real-rooted. Every strict local maximum of a real-rooted polynomial is nonnegative and every strict local minimum nonpositive, by interlacing with the derivative. Thus the double roots of $`P`$ are all maxima or all minima, according to the sign of $`4B`$. Between consecutive double roots there is an even number of simple roots.

**Two paths.** Let $`\mu_1<\cdots<\mu_d`$ be the double roots, for now taking $`d>0`$. Give one path all distinct eigenvalues, once each, and a second path just the $`\mu_i`$, once each. Write $`P_1,P_2`$ for their monic characteristic polynomials. The sign of $`P_1'(\mu_i)P_2'(\mu_i)`$ is independent of $`i`$ by the preceding parity condition.

On either path prescribe positive squared first coordinates $`w_j`$ of normalized eigenvectors, summing to one. A Jacobi matrix with positive edge weights realizing these data depends real analytically on the simple spectrum and weights. Indeed, orthonormalize the monomials with positive leading coefficients for the discrete measure with these masses and use the matrix of multiplication by the variable. If $`b_*`$ is the product of path edge weights and $`P_*`$ the path polynomial, comparison of residues of the endpoint resolvent entry $`b_*/P_*(z)`$ gives

```math
\frac{u_j(\mathrm{last})}{u_j(1)}
=\frac{b_*}{P_*'(\lambda_j)w_j}.
```

This includes a singleton by the empty product convention. Fix the second path's weights. For the shared eigenvalues prescribe on the first path

```math
w_{1,i}\ \propto\
\frac1{|P_1'(\mu_i)P_2'(\mu_i)|\,w_{2,i}},
```

leaving positive mass for every simple root if present. Then the product $`r_i`$ of the two endpoint ratios at $`\mu_i`$ has a common nonzero value $`r`$.

**Joining the paths.** Connect the two first vertices by an edge of weight $`t\alpha`$ and the two last vertices by an edge of weight $`t`$. This yields the cycle for nonzero $`t,\alpha`$, even when the second path is a singleton since the first then has at least two vertices. At $`t=0,\ \alpha=-r`$ take the path data just constructed. Use the following $`n+d`$ parameters besides $`t`$.

* Vary the two path spectra separately, giving $`n`$ variables.
* Vary $`\log(w_{1,i}/w_{1,d})`$ for $`i< d`$, keeping the total shared mass fixed.
* Vary $`\alpha`$.

Around each original distinct eigenvalue take a small disjoint contour. Form the analytic spectral projection for this cluster and apply it to the corresponding unit path eigenvectors, themselves varying analytically with the path data. Multiplication on the right by the inverse positive square root of their Gram matrix gives an analytic orthonormal frame. Write $`M`$ for the symmetric block of the joined matrix in each such frame.

Prescribe the $`n`$ diagonal entries of these blocks to equal their original values. In each double cluster also impose $`M_{12}/t=0`$. The quotient extends analytically since at $`t=0`$ the paths are separate for all nearby parameter values. With the path spectra fixed at their original values, its extension there is

```math
u_{1,i}(1)u_{2,i}(1)(\alpha+r_i).
```

Indeed, the terms differentiating the frame cancel by orthonormality because the block is scalar. Only the derivative of the two joining edges contributes.

These equations hold at the base point. Their Jacobian in the $`n+d`$ parameters is invertible. The diagonal equations at $`t=0`$ just record the two path spectra. In the remaining equations divide the differentials by the nonzero first-coordinate products. Each has coefficient one on $`\mathrm d\alpha`$. Subtracting the last from the others, with path spectra held fixed, gives

```math
\mathrm d r_i-\mathrm d r_d
=r\,\mathrm d\log|r_i/r_d|
=-r\,\mathrm d\log(w_{1,i}/w_{1,d}).
```

The edge products cancel in the ratio. This also handles $`d=1`$ with just the $`\alpha`$ variable. The implicit function theorem now preserves the prescribed blocks for sufficiently small nonzero $`t`$, keeping $`\alpha\ne0`$ and the Jacobian invertible. At fixed such $`t`$ we can restore the undivided off-diagonal equations without losing invertibility.

**Transversality.** At a solution, the blocks are scalar. The frame derivatives again cancel, so the derivatives of the blocks equal the compressions of the matrix variations to the eigenspaces. Hence symmetric variations supported on the diagonal and cycle edges map onto the direct sum of all symmetric eigenspace blocks. If $`d=0`$, start instead with the given simple spectrum on a diagonal matrix and add weight $`t`$ on each edge. The eigenvalue Jacobian in the diagonal entries starts at the identity, so the same implicit adjustment and surjectivity hold.

Any symmetric commuting $`X`$ belongs to this direct sum. If it vanishes on the diagonal and edges, it is Frobenius orthogonal to every supported variation, hence to every compressed variation, including itself. Thus $`X=0`$.

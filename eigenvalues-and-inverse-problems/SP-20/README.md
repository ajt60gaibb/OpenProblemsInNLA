# SP-20 — Bidiagonal SVD in linear work per triple

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Tight singular clusters can force costly reorthogonalization on both sides. A uniform linear cost per triple would make the bidiagonal stage competitive for small and large selections alike.

## Problem statement

For every upper bidiagonal $`B`$ of order $`n`$, for any prescribed $`k`$ singular-value indices compute the corresponding singular triples with unit vectors and nonnegative values in $`O(kn)`$ operations, satisfying $`\|Bv_i-\sigma_i u_i\|_2=O(nu\|B\|_2)`$ and $`|v_i^*v_j|,|u_i^*u_j|=O(nu)`$ for $`i\ne j`$, with $`u`$ unit roundoff.

## Relevance

Both singular-vector families must stay orthogonal even for tightly clustered values.

**Possible first step.** Test tightly clustered singular values. Monitor both orthogonality defects independently of the residual.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 3.8. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

A later MRRR implementation reports substantial empirical progress and difficult clusters. A uniform guarantee remains the target. See [arXiv 2610.30227](https://arxiv.org/abs/2610.30227). The displayed residual is the one in Problem 3.8. Requiring the adjoint residual as well would strengthen the statement.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Selected singular triplets of a bidiagonal matrix

A useful reduction separates constructing spectral frames from pairing the two families. Rescale the nonzero matrix so $`1/2\le\|B\|_2<4`$, put $`T=B^*B`$, $`S=BB^*`$ and $`w=u^4/1024`$. Suppose groups of requested ranks have disjoint intervals $`J`$ of width at most $`2w`$, each containing enough eigenvalues and lying within $`12w`$ of each assigned squared singular value. Choose orthonormal right frames in the corresponding spectral subspaces of $`T`$. If $`\inf J< u^2`$, take an independent left frame for $`S`$ on $`J`$ and return zero singular values. Both residuals are at most $`\sqrt{u^2+2w}`$. Otherwise put $`d_i=\|Bv_i\|\ge u`$ and $`u_i=Bv_i/d_i`$. Then

```math
|d_i-\sigma_i|\le12w/u,\qquad
\|B^*u_i-d_iv_i\|\le 2w/u,\qquad
|u_i^*u_j|\le 2w/u^2\quad(i\ne j).
```

Indeed $`d_i^2\in J`$ and $`T-d_i^2 I`$ has norm at most $`2w`$ on this subspace. Distinct groups are orthogonal on both sides by $`SB=BT`$. Thus the pairing step accommodates multiplicities, zeros and the additional adjoint residual.

For an inner spectral projector $`P`$ inside $`P_J`$, suppose starting columns satisfy $`\|V\|\le\epsilon^{-A}`$ and $`\sigma_{\min}(PV)\ge\epsilon^A`$. A filter with magnitude at least $`m>0`$ inside and at most $`m\epsilon^{2A+40}`$ outside $`J`$ gives $`\sigma_{\min}(F(T)V)\ge m\epsilon^A`$ and leakage at most $`m\epsilon^{A+40}`$. Projecting an orthonormal basis of the filtered range into $`J`$ and taking its polar factor changes it by at most $`2\epsilon^{40}`$. The notes propose $`\epsilon=2^{-q}`$ with $`q=-\log_2u+\lceil\log_2(16n)\rceil`$. The proposed $`O(nkq)`$ extended-precision cost still requires stable interval selection, filtering and structured orthogonalization at that cost. Dense QR of a large cluster does not provide the required guarantee.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-20 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

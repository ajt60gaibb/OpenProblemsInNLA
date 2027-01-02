# SP-17 — A signature test for the spectrum of a compression

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Given a non-Hermitian complex matrix $`A`$ of order $`n`$ and $`1< k< n`$, find a spectral or geometric necessary-and-sufficient test for a multiset of $`k`$ complex numbers to be the spectrum of $`Q^*AQ`$ for some $`Q^*Q=I_k`$, without searching over all subspaces. The objective is an explicit criterion in terms of the matrix data, beyond applying general quantifier elimination to a system in the entries of $`Q`$.

**Source.** Amsel et al. (2026), Simons workshop, Problem 3.6. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

## Proposed solution

Here is a finite signature criterion. It uses real algebraic methods and can be very large. It treats feasibility, leaving the distribution question in [Amsel et al., Problem 3.6](https://arxiv.org/pdf/2602.05394#page=25) aside.

Let $`p`$ be monic with the prescribed roots. Write $`X\in\mathbb R^m`$, $`m=2\binom nk`$, for the real and imaginary coordinates of $`\xi\in\bigwedge^k\mathbb C^n`$ in the standard exterior basis. Set

```math
f(X)=\sum_{j=0}^k\left|[z^j]\left(\xi^*\big(\bigwedge^k(zI-A)\big)\xi-p(z)\right)\right|^2
+\sum_\lambda\|(\iota_\lambda\xi)\wedge\xi\|^2,
```

where contractions use the standard dual exterior basis of degree $`k-1`$. The polynomial has degree at most four and contains $`(\|X\|^2-1)^2`$ as a summand. A unit simple vector gives the compression characteristic polynomial by the determinant formula for exterior products. Conversely a zero of $`f`$ gives a unit simple vector. Indeed, choose a nonzero exterior coordinate and contract against each of the $`k`$ subsets of size $`k-1`$ of its indices. The resulting vectors are independent by restriction to the chosen coordinates. Each wedges to zero against $`\xi`$, so expanding in a basis starting with those vectors forces $`\xi`$ to be a multiple of their wedge. Orthonormalization and adjustment of phase recover $`Q`$.

For a positive parameter $`s`$ set $`F=f+s\sum_i X_i^6`$ and $`g=s-F`$. On the monomials $`X^\alpha`$ with $`0\le\alpha_i\le4`$, form multiplication matrices $`M_i`$ by multiplying by $`X_i`$ and reducing with

```math
X_i^5\longmapsto-\partial_i f/(6s).
```

These are the multiplication matrices in the critical point algebra of $`F`$. The leading monomials in graded order are pairwise coprime, so the gradient equations form a Gröbner basis. For $`u=1,g,g^2`$ form the real symmetric matrices

```math
(H_u)_{\alpha\beta}=\mathop{\mathrm{tr}}\nolimits (u(M)M^{\alpha+\beta}).
```

Writing $`\sigma`$ for the number of positive minus negative eigenvalues, the criterion is

```math
2\sigma(H_1)+\sigma(H_g)-\sigma(H_{g^2})>0
```

for sufficiently small positive $`s`$. Symmetric elimination over rational functions of $`s`$ computes these signatures by the signs of the leading terms at zero. If only off-diagonal entries remain, the sum of two suitable basis vectors gives a nonzero pivot.

Indeed each signature sums the signs of $`u`$ at the distinct real critical points. In the decomposition into local factors nilpotents lie in the trace radical. On a real residue field the form is multiplication by the value of $`u`$ times the positive local length. A conjugate pair gives a real part of complex multiplication with signature zero. The left side thus counts twice the real critical points where $`F\le s`$. If $`f`$ has a zero it has norm one, so $`\min F\le s`$ and this minimum is attained. Otherwise coercivity gives $`\min f>0`$, excluding such a point for small $`s`$. This proves the criterion without a search over subspaces.

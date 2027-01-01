# MI-40 — The exact real Grothendieck constant

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Closing the gap requires matching the worst possible vector construction with a rounding argument in all dimensions. The optimum controls approximation guarantees across operator theory, optimization and theoretical computer science.

## Problem statement

Determine the least $`K`$ such that for every real rectangular $`A`$, the maximum of $`|\sum_{ij}a_{ij}\langle u_i,v_j\rangle|`$ over real unit vectors of arbitrary common dimension is at most $`K`$ times its maximum over scalar signs.

## Relevance

This is the sharp worst-case loss in replacing an induced $`\ell_\infty`$-to-$`\ell_1`$ norm computation by a semidefinite program.

## References and status check

Saha et al. (2026), abstract and main bounds. [arXiv 2608.11158](https://arxiv.org/abs/2608.11158).

The paper reports a lower bound $`6\pi/11`$ and an upper bound below Krivine’s value. Subsequent numerical bounds still leave a gap. [arXiv 2609.20074](https://arxiv.org/abs/2609.20074)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Rational bounds for the real Grothendieck constant

A rational enclosure can be built using one finite Gram matrix. Compare [Raghavendra and Steurer, §3.6](https://www.dsteurer.org/paper/grothendieck.pdf) on arbitrary accuracy and [Zhang and Yang, §§3–4](https://hexagonmath.org/pdf/2612.02314v1) on finite Gaussian rounding and the asymptotic loss. Denote the vector and sign maxima by $`V(A)`$ and $`B(A)`$. For $`d\ge8`$ let $`L=\lceil\log_2d\rceil`$ and form the list $`w_z`$ by rounding $`z/\|z\|`$ toward zero in multiples of $`d^{-3}`$ for every $`z\in\mathbb Z^d`$ with $`0<\|z\|\le dL+\sqrt d`$. Use its Gram matrix $`W`$ in the rational linear program

```math
R_d=\max_{B(A)\le1}\langle A,W\rangle_F,\qquad
R_d\le K\le\frac{R_d}{1-2\eta_d},\qquad
\eta_d=1-\left(1-\frac1{2d}\right)
\left(1-\frac1{2dL^2}-\frac1{d^2}\right)^2.
```

The lower bound extends the list to unit vectors by adding orthogonal coordinates separately on each side. For a standard Gaussian $`X\in\mathbb R^d`$ choose $`f(X)=w_z`$ by rounding $`dLX/\|X\|`$ to the nearest lattice point. The linear projection $`MX`$ with $`M=\mathbb E[f(X)X^\top]`$ has $`\|M\|_F^2\ge(\mathrm{tr}M)^2/d\ge1-\eta_d`$, by the rounding error and $`(\mathbb E\|X\|)^2/d\ge1-1/(2d)`$.

Apply the same Gaussian matrix to each optimal vector before rounding. Gaussian conditioning kills cross terms between linear and residual parts. The residuals have squared mean norm at most $`\eta_d`$, so the expected rounded objective is at least $`(1-2\eta_d)V(A)`$. Grouping rows and columns by rounded values cannot increase the sign maximum, giving the upper bound. These programs grow rapidly and supply neither a practical numerical record nor an exact value.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-40 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

# IE-30 — How far can one average the condition number?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Linear systems  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A sharp threshold would identify how little spectral information a dense solver needs and connect the cost of solving to Schatten estimates. Lower bounds must cover algorithms that read the entire matrix.

## Problem statement

For general nonsingular real $`n\times n`$ matrices, find the infimum of $`p>0`$ allowing a solve of $`Ax=b`$ to inverse-polynomial relative residual in $`\widetilde O(n^2\bar\kappa_p)`$ real arithmetic operations, where $`\bar\kappa_p=(n^{-1}\sum_i(\sigma_i/\sigma_n)^p)^{1/p}`$ and $`\sigma_n`$ is smallest. Decide endpoint attainment.

## Relevance

A few large singular values can make the usual condition number a poor predictor of work.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 2.6. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

The survey gives the dense guarantee for $`p>1/2`$ and a different sufficient exponent for positive semidefinite systems. [KE-01](../../linear-systems-and-elimination/KE-01/README.md) asks for a sparse outlier bound.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Averaged conditioning in exact real arithmetic

In the direct-access model with unit-cost **unbounded exact real registers** and comparisons, the note proposes infimum zero for the positive exponents in [Amsel et al., Problem 2.6](https://arxiv.org/abs/2602.05394v3). The key is the packing device also discussed in [KE-01](../KE-01/README.md). For integer matrices with entries bounded by $`M`$, set $`D=nM^2`$, $`B=4D+2`$. Pack each column of the left factor into a single number in base $`B`$, starting at the lowest power for row one. Multiplying this one row of packed values by the right factor produces packed output columns. Lower places perturb each leading digit by at most $`D/(B-1)<1/4`$, so comparisons at half-integers recover every digit without a floor instruction. After clearing dyadic denominators this costs $`O(n^2\log(2D))`$ operations.

Normalize $`H=A/(n\|A\|_{\max})`$ and guess $`\kappa_2(A)\le2^s`$. Set $`W=n2^s`$, $`t=2\lceil\log_2 n\rceil+2s+\lceil\log_2(1/\varepsilon)\rceil+4`$ and round to the mesh $`h=2^{-10t}`$ by $`Q`$. With $`H'=Q(H)`$, start at $`X_0=(H')^T`$ and use

```math
X_{j+1}=Q(2X_j-X_j(H'X_j)),\qquad
\|I-HX_{j+1}\|_2\le\|I-HX_j\|_2^2+nh(1+9W^2).
```

The bound holds for a correct guess while the residual norm is at most two, since then $`\|X_j\|_2\le3W`$. Comparing to $`(1-W^{-2})^{2^j}`$ bounds the accumulated excess by $`2^{-5t}`$ through step $`t`$. Abandon a trial if any entry exceeds $`4W`$, and double $`s`$ after failure of the trial or exact residual test. The cutoff keeps packed input digits at $`O(t)`$ bits even for failed trials. Starting at $`s=\lceil\log_2 n\rceil+\lceil\log_2(1/\varepsilon)\rceil+1`$ gives total cost $`O(n^2(1+\log(n\kappa_2(A)/\varepsilon))^2)`$. For fixed $`p>0`$, $`\kappa_2(A)\le n^{1/p}\bar\kappa_p`$ yields the requested bound. This leaves the geometric-mean endpoint and bit complexity unresolved.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-30 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

# IE-43 — Conjugate gradients as the inner solver in SPIR

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Least squares  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-31

**Rating rationale:** Separate triangular solves perturb the effective operator at each step, complicating conjugacy estimates. A bound would support a simple inner iteration for stable sketched least squares.

## Problem statement

Let $`A`$ have full column rank with $`\kappa_2(A)u\ll1`$, where $`u`$ is roundoff. Let $`\widehat R`$ come from Householder QR of $`SA`$, with stable sketch application and distortion at most $`0.9`$ on $`\mathop{\mathrm{range}}\nolimits(A)`$. For $`M=\widehat R^{-\top}A^\top A\widehat R^{-1}`$, does ordinary floating-point CG from zero, applying the four factors separately, deliver $`\|\widehat y-M^{-1}c\|_2\lesssim\kappa_2(A)u\|c\|_2`$ for every $`c`$ within $`O(\log(1/u))`$ steps, with the dimension factors of §6?

## Relevance

The bound would justify a parameter-free least-squares solver with two refinement steps.

**Possible first step.** Track the residual gap when the four factors of the preconditioned matrix are applied separately in finite precision. The Lanczos result gives a benchmark.

## References and status check

Epperly, Meier & Nakatsukasa (2025 revision), Algorithm 3, §4.4 and (6.2). [*Fast randomized least-squares solvers can be just as accurate and stable as classical direct solvers*](https://arxiv.org/abs/2406.03468).

The authors prove stability for a Lanczos inner solver and leave the CG version as a conjecture. The target is forward accuracy of a well-conditioned preconditioned system under inexact applications, distinct from [IE-20](../../linear-systems-and-elimination/IE-20/README.md).

## Submitted Lean result — 2026-12-30

Nima Sahraneshinsamani submitted a Lean 4.35.0 proof for a model of
rounded conjugate gradients with an inexact matrix–vector product.
An independent build and fresh kernel replay checked both solution
exports with the standard Lean axioms. The pinned theorem `IE43.Solution.ie43_spir_cg_corollary` assumes a
`FPCGTrace` and smallness bounds on the product error and dot-product
roundoff. With the stated spectral bounds, it gives a forward error
proportional to $`(\varepsilon+(1+k_*)u)\|c\|_2`$ at the prescribed
iteration count $`k_*`$ or an earlier zero residual.
[Submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/511#issuecomment-8227429268) ·
[Pinned Lean theorem](https://github.com/snima/ie43-spir-cg/blob/0abf29b372fd1b3a677908d61d5ad6a63f8666ee/lean-ie43/Solution.lean).

The accompanying argument uses Proposition 6.6 to bound the error of
the four-factor product by $`\varepsilon=c_{\mathrm{app}}(m,n)\kappa_2(A)u`$.
It uses $`n\ge\log(1/(\kappa_2(A)u))`$, as in Theorem 8.2, to absorb the
$`k_*u`$ term into a dimension factor. The stated catalog hypotheses
still need to justify the trace and smallness conditions and control
that term across the full precision range. An allowed diagonal sketch
with $`\kappa_2(M)=225`$ in binary64 falls outside the smallness conditions
even when the dimension assumption holds. The entry remains **Open**.
[Independent replay and scope check](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/511#issuecomment-8232233311).
[Published preprint](https://doi.org/10.5281/zenodo.25800898) ·
[Accompanying argument, §2](https://github.com/snima/ie43-spir-cg/blob/0abf29b372fd1b3a677908d61d5ad6a63f8666ee/proofs/02_ie43_complete_paper_proof.md) ·
[Epperly–Meier–Nakatsukasa, Proposition 6.6 and Theorem 8.2](https://arxiv.org/html/2406.03468v3).

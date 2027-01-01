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

## Updated Lean submission — 2027-01-01

Nima Sahraneshinsamani submitted a second Lean 4.35.0 theorem,
`IE43.Solution.Spir.cg_inner_solver`. It addresses the scope gap described
above and does not use `FPCGTrace` or the earlier smallness conditions.
The statement writes out the Householder QR loop, both triangular
solves, the products with $`A`$ and $`A^\top`$, and CG, with one relative
error of size at most $`u`$ per operation. The accuracy of
$`\widehat R`$ and of the solves is proved.
[Statement](https://github.com/snima/ie43-spir-cg/blob/21dfe8fe9560dd49a5da582f32b09abce6075d39/lean-ie43/Challenge.lean) ·
[Proof](https://github.com/snima/ie43-spir-cg/blob/21dfe8fe9560dd49a5da582f32b09abce6075d39/lean-ie43/Solution.lean) ·
[Readable proof](https://github.com/snima/ie43-spir-cg/blob/21dfe8fe9560dd49a5da582f32b09abce6075d39/proofs/03_operation_level_theorem.md) ·
[Scope and limits](https://github.com/snima/ie43-spir-cg/blob/21dfe8fe9560dd49a5da582f32b09abce6075d39/README.md).

**Hypotheses.** The sketch has distortion at most $`0.9`$ and
$`n\le d\le n^3`$ rows. The stored sketch $`B`$ satisfies
$`\|Bx-SAx\|_2\le b\,u\,\|A\|_2\|x\|_2`$. The precision condition is
$`P(m,n,b)\,\kappa_2(A)u\le1`$, where $`D=31284n^2+264mn+60000n`$ and
$`P=5\cdot10^7D+2m+500(b+600n^5)`$.

**Conclusion.** CG from zero stops within
$`\lceil5040\log(21/u)\rceil`$ steps, all its denominators are nonzero, and
$`\|\widehat y-M^{-1}c\|_2\le C(m,n)\,\kappa_2(A)u\,\|c\|_2`$ for an explicit
polynomial $`C`$. The $`k_*u`$ term is absorbed without assuming
$`n\ge\log(1/(\kappa_2(A)u))`$.

**General form.** `IE43.Solution.Spir.cg_inner_solver_stable` assumes only
standard error bounds for QR, the solves, the products and the CG
operations. It does not fix an implementation and has no bound on $`d`$.
The dimension factors of those bounds enter the precision condition and
the error bound.

**Diagonal example.** The theorem `IE43.Solution.Spir.diagonal_example` treats
$`A=I_{64}`$ and $`S=\mathrm{diag}(1/8,15/8,1,\ldots,1)`$ in binary64, where
$`\kappa_2(M)=225`$ without rounding. The precision condition holds with
$`P\kappa_2(A)u<0.78`$ for $`b\le10^6`$. CG stops within 44000 steps with
error at most $`\|c\|_2/30000`$.

**Limits.** Overflow and underflow are not modelled. The operation-level
theorem covers the unblocked Householder loop, with or without fused
multiply-add. For a blocked QR the general form applies once a backward
error bound for that QR is supplied. Stable sketch application is assumed,
as in the problem statement. The constants are very large: in binary64 with
$`m=n=64`$ and $`b=0`$, the operation-level condition allows
$`\kappa_2(A)`$ only up to about $`1.29`$. The cited preprint does not contain
these theorems.

In the companion repository the build, the axiom check and the kernel
replay of all 37 modules passed. The statements and proofs have not been
independently reviewed, and this submission does not change the **Open**
status.

## Finite-precision CG inside SPIR

The note complements the earlier CG result by Nima Sahraneshinsamani. It proposes an iteration bound of $`O(\min(n,\log(1/u)))`$ for the inner solve. It uses the stability conventions of [Epperly, Meier and Nakatsukasa, §6](https://arxiv.org/abs/2406.03468v3) and excludes underflow and overflow. The analysis requires $`\kappa_2(A)u`$ times a dimension polynomial to be small.

The four-factor application error is bounded by $`\eta\|p\|`$ with $`\eta\lesssim\kappa_2(A)u`$. For instance, a backward-stable solve $`(\widehat R+D)x=p`$ exploits the bounded norm of $`A\widehat R^{-1}`$ through the identity

```math
Ax-A\widehat R^{-1}p=-A\widehat R^{-1}Dx.
```

Write $`\rho_i=\|r_i\|`$, $`\theta_i=\rho_i/\rho_{i-1}`$ and $`\epsilon=\eta+nu`$. The proposed argument first controls adjacent directions and derives geometric decay of the computed residuals with a true residual gap of order $`(\epsilon+ju)\|c\|`$ at step $`j`$. To cap the accumulation term, take $`\ell=\lceil Cn\rceil`$, set $`v_i=(-1)^ir_i/\rho_i`$, $`V=[v_0,\ldots,v_{\ell-1}]`$ and $`J=L\,\mathrm{diag}(\alpha_i^{-1})L^T`$, where $`L`$ is unit lower bidiagonal with subdiagonal $`\theta_i`$. The $`\alpha_i`$ are the CG step sizes.

The key test polynomial on a common spectral interval $`[a,b]\subset(0,\infty)`$ for $`M,J`$ is

```math
P(x)=(1-x/b)^{\ell-1-n}\prod_{i=1}^n(1-x/\lambda_i(M)).
```

It annihilates $`M`$ and has bounded $`\ell\max_{[a,b]}|P'|`$ for sufficiently large fixed $`C`$. The note uses approximate intertwining of $`V`$ with $`J,M`$ and of the strictly upper part of $`V^TV`$ with $`J`$ to estimate $`w=P(J)e_1`$. Tridiagonality makes $`e_\ell^TJ^{-1}e_1=e_\ell^TJ^{-1}w`$, because $`(1-P(x))/x`$ has degree at most $`\ell-2`$. The left side has magnitude $`\alpha_{\ell-1}\rho_{\ell-1}/\rho_0`$. Thus the proposed $`\|w\|=O(\epsilon)`$ estimate would suffice for the dimension cap. The required rounding-error and commutator bounds are part of this informal argument, separate from the Lean submissions.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-43 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.

# SP-03 — The Euclidean distance degree of the real symplectic group

**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Lean verified  
**Last checked:** 2026-12-27  

**Rating rationale:** Challenging reflects an all-ranks algebraic critical-point count with only low-rank computations; specialist impact concerns the algebraic complexity of symplectic matrix nearness.

## Lean proof and verification evidence — 2026-12-27

**Negative resolution.** Ashhad Khan proves that the generic degree at rank four is $`D_4=31{,}392`$. The displayed formula predicts $`2^{16}+2^7=65{,}664`$. The upper bound uses a symmetric algebraic specialization, and the lower bound counts 30,976 regular critical points and 416 escaping critical points on a common deformation. [Pinned manuscript](https://github.com/akhan343/Mathematics/blob/dfcee5b7f6af44f223fcdf7bd21cbfec016ef69c/symplectic-ed/symplectic.pdf) · [Submission #461](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/461).

`SP03.critical_count_four` gives a nonempty principal Zariski-open subset of the full complex eight-by-eight data space. On that subset it exhibits a bijection between the critical matrices and `Fin 31392`. Its equations use the standard block $`J`$ and ordinary transpose, with the tangent-space condition in the displayed target. `SP03.generic_count_four` states the same count in the project’s predicate, and `SP03.sp03_counterexample` refutes the all-rank conjecture. [Pinned declarations](https://github.com/akhan343/Mathematics/blob/dfcee5b7f6af44f223fcdf7bd21cbfec016ef69c/symplectic-ed/lean/SP03/SymExact.lean).

The catalog reviewed the source statement and the author’s public verification record accompanying the 26 December 2026 report. The recorded kernel replay of `SP03.SymExact` and `SP03.Main` exited successfully. The target declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The project pins Lean 4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and Tau Ceti `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. [Toolchain](https://github.com/akhan343/Mathematics/blob/dfcee5b7f6af44f223fcdf7bd21cbfec016ef69c/lean-toolchain) · [Dependency manifest](https://github.com/akhan343/Mathematics/blob/dfcee5b7f6af44f223fcdf7bd21cbfec016ef69c/lake-manifest.json) · [Kernel replay](https://github.com/akhan343/Mathematics/blob/dfcee5b7f6af44f223fcdf7bd21cbfec016ef69c/symplectic-ed/logs/sym-exact-replay.txt) · [Axiom report](https://github.com/akhan343/Mathematics/blob/dfcee5b7f6af44f223fcdf7bd21cbfec016ef69c/symplectic-ed/logs/axioms.txt).

From the root of the pinned checkout, run

```
lake exe cache get
lake build SP03
lake env lean symplectic-ed/lean/SP03/SymExact.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose \
  SP03.Main SP03.SymExact
```

## Proposed negative resolution — 20 December 2026

The [18 December manuscript](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/symplectic-ed/symplectic.pdf) from [akhan343](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/461) claims $`D_4=31{,}392`$ for generic complex data and the bilinear Frobenius objective, against the conjectured $`65{,}664`$. The finite formula relies on geometric completeness and a logarithmic characteristic-class calculation (Lemma 5.1), both awaiting independent review. Lean checks supporting algebra and conditional arithmetic.

The submitter separately reports $`D_4\ge31{,}186`$ by replaying the contraction checks for Holden's 31,183 archived roots and certifying three additional separated simple roots. The submission discloses substantial AI assistance. [Verification scope](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/symplectic-ed/REPORT.md) · [Certificates and replay instructions](https://github.com/akhan343/Mathematics/tree/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/symplectic-ed#reproduce-the-results).

## Supporting Stein reduction and critical-point certificates — 14 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation). The [report](../../references/holden-sp-continuations-2026-09-14/SP-03/report.pdf), Sections 3–8, supplies the reciprocal-eigenvalue denominator factorization, Stein normal form, Euler-characteristic and parity arguments, and zero-coupling boundary analysis. These supporting results do not evaluate the generic degree in all ranks. The submitted certificates report 543 simple rank-three roots and 31,183 rank-four roots; parity yields lower bounds 544 and 31,184, not completeness. The independent audit distinguishes complete low-rank reruns from sampled rank-four checking. The new all-rank parity theorem is recorded as partial progress. The proposed all-rank formula remained open at that review.

See the [independent informal Codex AI-agent review](../../references/holden-sp-continuations-2026-09-14/SP-03/independent-review.md) for the exact audited scope and checks, and the [submission record](../../references/holden-sp-continuations-2026-09-14/README.md) for verified affiliation, original materials and reproduction details. No full resolution, external human peer review, formal verification or historical novelty is claimed. No Lean verification was performed.

## Supporting algebraic reduction — 12 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) gives [a skew-multiplier reduction](../../references/holden-spectral-2026-09-12/SP-03/proof.md) to a saturated quartic system on the regular locus and proves that generic critical points avoid the singular denominator. An [independent informal Codex AI-agent audit](../../references/holden-spectral-2026-09-12/verification/SP-09-SP-07-SP-03-review.md) passed this reduction. It does not count new generic critical points; the rederived $`D_1=4`$ is already due to Baaijens and Draisma. The all-ranks formula remained open at that review. [Submission and verified affiliation](../../references/holden-spectral-2026-09-12/README.md). No novelty, external human peer review or formal verification is claimed.


For each $`m\ge1`$, set

```math
J=\begin{pmatrix}0&I_m\\-I_m&0\end{pmatrix},\qquad
\mathop{\mathrm{Sp}}\nolimits_{2m}(\mathbb C)=
\{X\in\mathbb C^{2m\times2m}:X^TJX=J\}.
```

For a generic data matrix $`U\in\mathbb C^{2m\times2m}`$, let $`D_m`$ be the number of complex critical points on this variety of

```math
f_U(X)=\mathop{\mathrm{tr}}\nolimits\bigl((X-U)^T(X-U)\bigr).
```

This is the complexification of squared real Frobenius distance; the transpose is not a conjugate transpose. Equivalently, count the solutions $`X`$ of $`X^TJX=J`$ and

```math
\mathop{\mathrm{tr}}\nolimits\bigl((U-X)^TXH\bigr)=0
\quad\text{for every }H\in\mathbb C^{2m\times2m}
\text{ satisfying }H^TJ+JH=0.
```

“Generic” means outside a proper Zariski-closed set where the finite critical-point count can change. Is

```math
D_m=2^{m^2}+2^{\,2m-1}
\qquad\text{for every }m\ge1?
```

## Relevance
 $`D_m`$ measures the algebraic complexity of finding the nearest real symplectic matrix. This is a structured matrix nearness problem, relevant when numerical approximations should preserve a symplectic form. The standard Frobenius inner product and the displayed $`J`$ are part of the problem.

## References

- J. A. Baaijens and J. Draisma, *Euclidean distance degrees of real algebraic groups*, Linear Algebra and its Applications 467 (2015), 174–187, §5, p.187: proposed formula immediately before Problem 5.1; §2 for critical equations ([version of record](https://pure.tue.nl/ws/files/3846347/391917266748824.pdf); [journal](https://doi.org/10.1016/j.laa.2014.11.012)).
- Z. Lai, L.-H. Lim, and K. Ye, *Euclidean Distance Degree in Manifold Optimization*, SIAM Journal on Optimization 35 (2025), 2402–2422, related ED-degree results for flag, Grassmann, and Stiefel models ([journal](https://doi.org/10.1137/25M1735032)).

## Status check — 2026-09-08
 The source computed $`D_1=4`$, $`D_2=24`$, and $`D_3=544`$, and explicitly proposed the displayed pattern. It did not assert a proof. Searches for “symplectic group”, “Euclidean distance degree”, “ED degree”, “544”, and 2024–2026 found no proof, counterexample, or additional general formula. The 2025 related article's abstract treats different manifold families. No recent explicit reaffirmation of this exact formula was located.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

## Audit update — 2026-09-10

Rechecked [Baaijens–Draisma](https://pure.tue.nl/ws/files/3846347/391917266748824.pdf), §5: the general expression is proposed from small-rank computations, without a proof. Searches for symplectic Euclidean distance degrees and subsequent matrix-manifold ED-degree work found no derivation of this formula. Importance is narrowed to specialist because the requested output is a specific algebraic degree, rather than a general symplectic projection algorithm.

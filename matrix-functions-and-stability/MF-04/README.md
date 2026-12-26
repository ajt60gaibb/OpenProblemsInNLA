# MF-04 — Finiteness for nonnegative rational matrix families

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** broadly interesting  
**Rating rationale:** Extreme because rational-input finiteness is a longstanding barrier in joint spectral-radius theory; its consequences reach control, combinatorics, and exact computation.  
**Status:** Lean verified

**Last checked:** 2026-12-26

## Resolution — 26 December 2026

**Disproved by Zecheng Li.** Theorem 1 and its finiteness consequence in
Section 1 give a pair of strictly positive integer matrices of order
2,239,488 for which no nonempty product realizes the joint spectral radius. The same pair has a transcendental joint
spectral radius, resolving [MF-10](../MF-10/README.md).
[Preprint](https://doi.org/10.5281/zenodo.25294710) ·
[Verification evidence](#lean-proof-and-verification-evidence).

## Context and notation

The joint spectral radius of a nonempty compact set $`\mathcal M\subset\mathbb C^{d\times d}`$ is

```math
\widehat\rho(\mathcal M)=\lim_{k\to\infty}
\max_{A_1,\ldots,A_k\in\mathcal M}\|A_k\cdots A_1\|_2^{1/k}.
```

This definition also applies to finite real matrix sets. The ordinary spectral
radius of one matrix is written $`\rho(A)`$.

## Problem statement

Does every finite nonempty set
$`\mathcal M\subset\mathbb Q_{\ge0}^{d\times d}`$, for every positive integer
$`d`$, admit a positive integer $`k`$ and matrices
$`A_1,\ldots,A_k\in\mathcal M`$ such that

```math
\widehat\rho(\mathcal M)=\rho(A_k\cdots A_1)^{1/k}?
```

The entries must be nonnegative rationals; unrestricted real entries change the
status. This asks whether a finite product realizes the asymptotic growth rate.

## Lean proof and verification evidence

[`JSR.Paper.op00161`](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/lean/JSR/OP00161.lean#L9) gives
a positive dimension, a nonempty finite set of rational matrices with
entrywise nonnegative entries, and excludes every nonempty product whose
normalized spectral radius equals the joint spectral radius. The
[Lean statement check](../../references/li-transcendental-jsr-2026-12-16/CatalogJSRAudit.lean) proves that the joint spectral radius in
this declaration is the limit of the maximal complex Euclidean operator
norm roots over all words. It also checks that the ordinary radius is the
largest modulus of a complex eigenvalue. The list order is the application
order in the retained question.

The [verification record](../../references/li-transcendental-jsr-2026-12-16/README.md) pins Lean 4.35.0, Mathlib, the
transitive dependencies and the proof source. The catalog rebuilt the
source, checked the statement adapter and replayed the proofs in a fresh
Lean kernel. The audited declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. [Dated replay log](../../references/li-transcendental-jsr-2026-12-16/replay-2026-12-26.log).

## References and status evidence

Jungers and Blondel,
[On the finiteness property for rational matrices](https://arxiv.org/abs/math/0702489),
Linear Algebra Appl. 428 (2008), 2283–2295,
[DOI](https://doi.org/10.1016/j.laa.2007.07.007), abstract and reduction theorems;
Jungers, *The Joint Spectral Radius: Theory and Applications*,
[Chapter 4](https://doi.org/10.1007/978-3-540-95980-9_5), pp. 63–74 (2009).
They reduce this question to pairs of binary matrices in arbitrary dimension.
Mejstrik,
[The finiteness conjecture for 3×3 binary matrices](https://arxiv.org/pdf/2505.10178),
§3 and Theorem 3.1, *Dolomites Research Notes on Approximation* 15 (2022), 24–38 (deposited on arXiv in 2025), treats the all-dimensions problem as open
while proving the binary-pair case in dimension three. Searches for rational
finiteness and binary-pair counterexamples through the check date found no
resolution of the general question. Equivalent binary formulations count once.

## Audit — 2026-09-10

Rechecked the [published Mejstrik paper](https://drna.padovauniversitypress.it/system/files/papers/MEJSTRIK.pdf), §3: binary pairs through dimension three are settled, while arbitrary dimensions remain open. Corrected its publication date to 2022; the [2025 arXiv date](https://arxiv.org/abs/2505.10178) is a deposit date. Rational-finiteness and later binary-pair searches found no general resolution.

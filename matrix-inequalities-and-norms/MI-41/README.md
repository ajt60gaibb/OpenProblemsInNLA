# MI-41 — Can three positive definite factors beat every grouped order in dimension two?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix products  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Lean verified  
**Last checked:** 2026-12-30

**Rating rationale:** Three factors permit competing eigendirections even in the plane. The exact threshold would clarify how ordering affects the norm of small positive definite products.

## Resolution (Lean-verified) — 1 January 2027

Susie Lu proves in Lean that the answer is yes. For the complex Hermitian positive definite matrices

```math
A=\begin{pmatrix}4&2+2i\\2-2i&4\end{pmatrix},\qquad
B=\begin{pmatrix}25&-4-i\\-4+i&24\end{pmatrix},\qquad
C=\begin{pmatrix}22&-1-i\\-1+i&25\end{pmatrix}
```

the word $`CBCBA^2`$, with $`d=2`$ copies of each, has a larger spectral norm than each of the six grouped products $`X^2Y^2Z^2`$.

The counterexample and its proof were obtained through interaction between the author and Claude Opus 5.5, and are verified in Lean.

A separate six-factor witness appears in the MI-41 note by `magna2645` in [#564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564).

### Lean proof and verification evidence

Folder [`mi41-counterexample/`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/8a3cc4f6aa0dde8d35e2314529e3c8056e9aba9a/mi41-counterexample) of `Susie-Lu/proofs-of-matrix-conjectures-in-lean` at commit `8a3cc4f` (Lean 4.34.1, Mathlib `d13f23b7`, all dependencies pinned). Its theorem `mi41_counterexample` states this page's question in Lean and proves it with no hypotheses. `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`. The folder's [`LEAN_VERIFICATION.md`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/8a3cc4f6aa0dde8d35e2314529e3c8056e9aba9a/mi41-counterexample/LEAN_VERIFICATION.md) compares the Lean statement with this page and gives the reproduction steps and the dated log. The catalog did not rerun these checks.

## Problem statement

Do real symmetric or complex Hermitian positive definite $`2\times2`$ matrices $`A_1,A_2,A_3`$, an integer $`d\ge2`$, and a word with $`d`$ copies of each exist whose spectral norm exceeds $`\max_{\pi\in S_3}\|A_{\pi(1)}^dA_{\pi(2)}^dA_{\pi(3)}^d\|_2`$?

## Relevance

This pinpoints the smallest matrix dimension where interleaving repeated factors could amplify their product beyond all grouped schedules.

## References and status check

Lavault (2026), §8, question 2. [Hexagon 2612.05301v1](https://hexagonmath.org/pdf/2612.05301v1).

The preprint gives violations in every dimension at least three. For two distinct factors the planar inequality holds.

The literature check through 30 December 2026 found no complete resolution of the stated target.

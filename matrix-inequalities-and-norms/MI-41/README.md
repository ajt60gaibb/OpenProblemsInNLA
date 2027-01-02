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

## Interleaving three positive definite factors

The example in the note is distinct from the one Susie Lu independently verified in Lean in [PR #565](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/565). Take

```math
A=\begin{pmatrix}11&1\\1&13\end{pmatrix},\qquad
B=\begin{pmatrix}3&0\\0&1\end{pmatrix},\qquad
C=\begin{pmatrix}11&-\mathrm i\\\mathrm i&13\end{pmatrix}.
```

Their determinants are $`142,3,142`$ and the leading diagonal entries are positive. For $`F(W)=\mathrm{tr}(W^*W)`$, exact multiplication gives

```math
\begin{aligned}
F(B^2CACA)&=20\,884\,509\,472,\\
F(B^2C^2A^2)&=20\,874\,631\,456,\\
F(A^2B^2C^2)&=20\,228\,774\,176.
\end{aligned}
```

The last two values exhaust the grouped products. Reversal takes adjoints, and conjugation of entries followed by unitary similarity with $`\mathrm{diag}(1,\mathrm i)`$ exchanges $`A,C`$ while fixing $`B`$. Every word has determinant $`\Delta=142^4\cdot3^2`$, so the larger root of $`s^2-F(W)s+\Delta^2=0`$ gives its squared spectral norm and increases with $`F(W)`$. The first word therefore wins strictly.

The note also proposes examples for every $`d\ge2`$. Set $`H(x,y,z)=\left(\begin{smallmatrix}z&x-\mathrm i y\\x+\mathrm i y&-z\end{smallmatrix}\right)`$ and take the exponentials of $`tH/(2d)`$ at directions $`a=(1,2,-1)`$, $`b=(2,1,-1)`$, $`c=(-3,-3,3)`$ as the new $`A,B,C`$. For the path $`R`$ adding the directions divided by $`d`$ in right-to-left word order, the anticommutator identity $`H(x)H(y)+H(y)H(x)=2(x\cdot y)I`$ gives

```math
F=2+t^2+t^4\left(\frac1{12}+\int(R_x^2+R_y^2)\,dR_z\right)+O(t^6).
```

The integral is $`6-1/(3d^2)`$ for $`C^d(AB)^d`$, versus $`17/3`$ or $`8/3`$ for grouped words according as $`C`$ is at an end or in the middle. The gap is at least $`1/4`$ and the Taylor remainder is uniform by bounded total generator norm. This extension concerns complex Hermitian matrices. The continuous switching variant in the note is a further question outside the original existence test.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-41 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The existing Lean verification does not cover this supplementary argument.

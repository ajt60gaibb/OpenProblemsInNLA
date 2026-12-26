# RA-01 · A linear pivot bound for randomly pivoted Cholesky

**Ezzeri Esa** · 13 December 2026 · **Solved, affirmative**

[Paper](paper.pdf) · [TeX](paper.tex) · [Original problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/randomized-and-low-rank-approximation/RA-01/README.md)

## What is settled

Theorem 1.2 (p. 1, proof on p. 14) gives a universal constant $`C=19`$. For every complex Hermitian
positive-semidefinite matrix of order $`n\ge1`$, integer $`1\le r\le n`$ and $`0<\varepsilon<1`$,

```math
\mathbb E\,\mathop{\mathrm{tr}}\nolimits R_k \le (1+\varepsilon)\sum_{j>r}\lambda_j(A),
\qquad k=\min\{n,\lceil19r/\varepsilon\rceil\}.
```

The algorithm samples from the current residual diagonal and makes the exact Schur update.
Zero residuals stay zero. The expectation is over those adaptive pivots. The bound requires no
decay assumption or eigenvector restriction. The smallest possible constant remains a separate question.

Proposition 1.3 (p. 2, proof on p. 11) compares the unordered pivot law with volume sampling.
Lemmas 3.1–5.1 bound the cost of this comparison using one Gaussian vector across all pivot sets.
Lemma 6.1 (pp. 11–14) turns the comparison into the pivot count. Lemma 2.1 covers exhaustion.
The paper credits the
[29 September manuscript](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/randomized-and-low-rank-approximation/RA-01/RA-01.pdf), especially §§2–5 and 7.

## Evidence and source files

Two AI agents independently reviewed the argument on 12 December 2026 and found no gap.
The [line-by-line Codex review](review-codex.md) and [separate Claude audit](review-claude.md) refer to
the [preserved proof](reviewed/RA-01.tex) and its [style](reviewed/style.tex). Their line numbers are for that version.
The 14-page paper expands the same argument. Its §§3–6 correspond to §§1–4 of the reviewed proof.
The expanded proof shows how the logarithms cancel in Lemma 3.1 and iterates the conditional
estimate in Step 4 of Lemma 6.1. In the example before Proposition 1.3, the second moment of the
likelihood ratio is 145/144.

These are informal audits under the [catalog policy](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/CONTRIBUTING.md#lean-verification).
The Lean file names in the paper refer to work in progress, described on p. 3. This folder contains
the written argument and its reviews. This submission makes no claim of external human peer review,
formal verification, priority or optimality of 19.

Run `latexmk -pdf paper.tex` here with [style.sty](style.sty), [refs.bib](refs.bib) and
[figures/phases.tex](figures/phases.tex) in place. The earlier source builds separately in `reviewed/`.

## AI disclosure

GPT 6.3 Astra constructs the proof. Claude Opus 5.5 formalizes it in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has not been established.

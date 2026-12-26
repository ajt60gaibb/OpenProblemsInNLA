# SP-09 · Finite repetition can decrease unitary-orbit distance

**Ezzeri Esa** · 15 December 2026 · **Lean verified, negative**

[Paper](paper.pdf) · [TeX](paper.tex) · [Original problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/9ce314fedcf74a73e7b90248adc1af28d56243a1/eigenvalues-and-inverse-problems/SP-09/README.md) ·
[Lean repository at `e05a1b8`](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/tree/e05a1b8cf34c46e1d86622c4f2db563b08a1aa69)

## What is settled

The answer to SP-09 is no. Theorem 1.2 (p. 1; proof in Sections 2–7, pp. 3–13) gives an explicit family of
diagonal complex matrices $`A(t),B(t)`$ of order 18 such that every sufficiently small $`t>0`$ gives

```math
\delta_{36}\bigl(A(t)^{(2)},B(t)^{(2)}\bigr)<\delta_{18}\bigl(A(t),B(t)\bigr).
```

Diagonal matrices are normal, so block repetition need not preserve the unitary-orbit distance of normal matrices:
once both are repeated, a larger unitary can mix the copies and bring the orbits closer. Repetition never increases
the distance. Theorem 1.4 (p. 3; proof in Section 8, pp. 13–17), a supplement on which repetition counts lower the distance,
is proved in the paper only.

The construction splits the eigenvalues of the rigid three-point pair of the manuscript retained with S. Holden's
[14 September 2026 report](../holden-sp-continuations-2026-09-14/README.md), using that report's reference geometry
and local coordinates. The manuscript's rigidity theorem (Theorem 3.1, p. 4) is checked with an exact certificate
generated for this proof; the earlier certificate's entries are not used.

## Evidence and source files

The written argument passed informal AI audits; the reports are in [reviews/](reviews/README.md). Each reader was a
fresh GPT 6.1 Sol agent with no part in writing the text, working from a frozen copy.

| Audit | Revision read | Scope and result |
| --- | --- | --- |
| [Reader test 1](reviews/2026-12-15-reader-1.md) | first revision | the whole paper; correct; 11 derivations requested, all written out |
| [Reader test 2](reviews/2026-12-15-reader-2.md) | second revision | the whole paper and the changes; correct; 3 inferences requested, all written out |
| [Reader test 3](reviews/2026-12-15-reader-3.md) | third revision | the whole paper and every change; correct; nothing requested |

Since reader test 3 the paper has changed only in its AI disclosure and model names; the mathematical text is
unchanged. Paths in the reports refer to the Lean repository, where the audited revisions are kept byte for byte
under `reviews/revisions/`. These are informal audits under the
[catalog policy](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/9ce314fedcf74a73e7b90248adc1af28d56243a1/CONTRIBUTING.md#lean-verification); no external human peer review is claimed.
The Lean verification evidence is on the [SP-09 page](../../eigenvalues-and-inverse-problems/SP-09/README.md#lean-proof-and-verification-evidence).

Run `latexmk -pdf paper.tex` here with [style.sty](style.sty), [refs.bib](refs.bib) and [figures/](figures/) in place.
The files are copied from the Lean repository at `e05a1b8` under its Apache-2.0 [license](LICENSE).

## AI disclosure

GPT 6.3 Astra constructs the proof. Claude Opus 5.5 and GPT 6.1 Sol formalize it in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has not been established.

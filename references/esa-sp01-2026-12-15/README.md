# SP-01 · The half-gap theorem for spectral subspaces

**Ezzeri Esa** · 15 December 2026 · **Lean verified, affirmative**

[Paper](paper.pdf) · [TeX](paper.tex) · [Original problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/9ce314fedcf74a73e7b90248adc1af28d56243a1/eigenvalues-and-inverse-problems/SP-01/README.md) ·
[Lean repository at `a793523`](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/tree/a793523df5c8f0a5e0f06b72fea90dc36701a83b)

## What is settled

Theorem 1.2 (p. 1; operator proof in Section 3, pp. 6–12) answers the full question. Let $`A`$ be a
self-adjoint, possibly unbounded operator whose spectrum splits into closed nonempty parts $`\sigma,\Sigma`$
at distance $`d>0`$, and let $`V`$ be bounded and self-adjoint. Then $`\|V\|<d/2`$ implies $`\|P-Q\|<1`$
for $`P=E_A(\sigma)`$ and $`Q=E_{A+V}(O_{d/2}(\sigma))`$. The parts may interlace, and no rank restriction
is imposed. Example 1.3 (p. 1) reaches $`\|P-Q\|=1`$ at $`\|V\|=d/2`$, so the constant $`1/2`$ is optimal.

## Evidence and source files

The written argument passed informal AI audits; the reports are in [reviews/](reviews/README.md).

| Audit | Reviewer, revision | Scope and result |
| --- | --- | --- |
| [Referee](reviews/2026-12-12-independent-ai-referee.md) | a Claude subagent with no prior context; first draft | correct; seven presentation fixes, applied |
| [Mathematics check](reviews/2026-12-13-ai-mathematics-check.md) | the Codex agent that assembled the merged revision | every derivation, including operators; correct |
| [Reader round one](reviews/2026-12-13-ai-reader-test-round-one.md) | the same Codex agent | six missing explanations; revised |
| [Reader test 1](reviews/2026-12-13-ai-reader-test-1.md) | an independent Codex agent; round two | the whole paper; pass, zero marks |
| [Reader test 2](reviews/2026-12-13-ai-reader-test-2.md) | a second independent Codex agent; round two | the whole paper; pass, zero marks |

The reviewed revisions are preserved byte for byte in [reviews/revisions/](reviews/revisions/). The final paper
keeps the round-two text; its later edits (Lean scope, Lean file references, AI disclosure) changed no mathematics.
Paths in the reports refer to the Lean repository. These are informal audits under the
[catalog policy](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/9ce314fedcf74a73e7b90248adc1af28d56243a1/CONTRIBUTING.md#lean-verification); no external human peer review is claimed.
The Lean verification evidence is on the [SP-01 page](../../eigenvalues-and-inverse-problems/SP-01/README.md#lean-proof-and-verification-evidence).

Run `latexmk -pdf paper.tex` here with [style.sty](style.sty), [refs.bib](refs.bib) and [figures/](figures/) in place.
The files are copied from the Lean repository at `a793523` under its Apache-2.0 [license](LICENSE).

## AI disclosure

GPT 6.3 Astra constructs the proof. Claude Opus 5.5 and GPT 6.1 Sol formalize it in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has not been established.

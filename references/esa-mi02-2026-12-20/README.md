# MI-02 · Bourin's crossed-Heinz inequality

**Ezzeri Esa** · 20 December 2026 · **Lean verified**

[Paper](paper.pdf) · [TeX](paper.tex) · [Original problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/matrix-inequalities-and-norms/MI-02/README.md) ·
[Lean repository at `da48e53`](https://github.com/savarin/NLA-MI-02-crossed-heinz-inequality/tree/da48e53bc7c28fc2ebb409d1218fc8960aeefd29)

## What is settled

Let $`A,B`$ be positive definite complex matrices of the same order $`n\ge1`$ and let $`0\le t\le1`$. Then
$`|||A^tB^{1-t}+B^tA^{1-t}|||\le|||A+B|||`$ for every unitarily invariant norm (Theorem 1, p. 1; proof pp. 2–7).
With $`q=\max(t,1-t)`$ the paper proves the stronger chain of weak majorizations

```math
s\Bigl(\frac{A^tB^{1-t}+B^tA^{1-t}}{2}\Bigr)\prec_w\lambda\Bigl(\Bigl(\frac{A^q+B^q}{2}\Bigr)^{1/q}\Bigr)\prec_w\lambda\Bigl(\frac{A+B}{2}\Bigr),
```

and for $`0<t<1`$ both conclusions extend to positive semidefinite inputs. The main step is a rational inequality
(Section 2). A dilation writes its left side as a product with a Hermitian factor; a convex function whose
derivative matches the remaining weights (Lemma 3, Section 4) turns a trace inequality, proved through a sign
symmetry of a logarithm (Lemma 2, Section 3), into every Ky Fan sum (Lemma 4, Section 5). The weak majorizations
and the semidefinite extension are proved in the paper only; Lean checks the norm inequality.

## Evidence and source files

The written argument passed two informal AI audits; the reports are in [reviews/](reviews/README.md).

| Audit | Revision read | Scope and result |
| --- | --- | --- |
| [Referee](reviews/2026-12-14-ai-referee.md) | the 6-page draft | every line; correct, with no gap |
| [Mathematics check](reviews/2026-12-15-ai-mathematics-check.md) | the same draft | five steps re-derived and Lemma 3 checked exactly over its whole range; correct |

Each audit was a fresh GPT 6.1 Sol agent with no part in writing the text. Since the audits the paper has gained
front matter (the question and its context, an example and what Lean checks), a Lean line under Theorem 1 and each
of Lemmas 2, 3 and 4, and closing sections; apart from the example's identity at t = 1/2, which Lean checks, the
mathematics is unchanged. The revision read is kept byte for byte
in the Lean repository's `reviews/revisions/`. These are informal audits under the
[catalog policy](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/682a9088485f7c080d1d9de70e72f5644421ea94/CONTRIBUTING.md#lean-verification); no external human peer review is claimed.
The Lean verification evidence is on the [MI-02 page](../../matrix-inequalities-and-norms/MI-02/README.md#lean-proof-and-verification-evidence).

Run `latexmk -pdf paper.tex` here with [style.sty](style.sty) and [refs.bib](refs.bib) in place. The files are
copied from the Lean repository at `da48e53` under its Apache-2.0 [license](LICENSE).

## AI disclosure

GPT 6.3 Astra constructs the proof. GPT 6.1 Sol checks it line by line. GPT 6.1 Sol and Claude Opus 5.5 formalize it in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has not been established.

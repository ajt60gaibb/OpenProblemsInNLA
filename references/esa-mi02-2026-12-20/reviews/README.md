# Reviews

Audits of the written proof in [paper.tex](../paper.tex). Each report gives its verdict first, then what was read
with its SHA-256, who read it, what was checked and how, and what was not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Referee](2026-12-14-ai-referee.md), 12-14 | the 6-page draft `MI-02.tex` (`059646ea…`) and the question (`059fe50c…`) | correct: the whole catalog inequality, with both weak majorizations; no gap |
| [Mathematics check](2026-12-15-ai-mathematics-check.md), 12-15 | the same draft (`059646ea…`) and the catalog's MI-02 page (`5769cf6d…`) | correct: the five steps its brief named and Lemma 3 over its whole range |

GPT 6.1 Sol, a fresh reader given only the question and the draft, read the draft line by line and found no gap;
its derivations are in [2026-12-14-ai-referee/](2026-12-14-ai-referee/). A separate, fresh GPT 6.1 Sol session then
re-derived five steps (the reduction, the dilation and normal form, the sign symmetry with Lemma 2, the trace
comparison with Lemma 4 and the final chain) and checked Lemma 3 exactly over its whole range. It wrote its verdict
before reading the first review. Its scripts and outputs are in
[2026-12-15-ai-mathematics-check/](2026-12-15-ai-mathematics-check/); the numerical tests there are supporting
evidence only. Its headings number the paper's lemmas one higher than the paper does: its Lemmas 3, 4 and 5 are the
paper's Lemmas 2, 3 and 4. Neither reviewer took part in writing the draft. No human has reviewed the proof.

The revision both audits read is kept byte for byte, with its PDF and the question, in the Lean repository's
`reviews/revisions/`. Folder names the audits mention are those they were written in.

Since the audits the paper has gained front matter (the title, abstract, the question with its context and
references, an example and what Lean checks), a Lean line under Theorem 1 and each of Lemmas 2, 3 and 4, and a
closing section with the AI disclosure and references; the template's document class replaces the draft's, and
the theorem and equation numbers are kept. The example's identity at t = 1/2 is new; it is the route the Lean
takes, and Lean checks it. The rest of the mathematics is unchanged.

# Reviews

Audits of the written proof in [paper.tex](../paper.tex). Each report gives its verdict first, then what was read
with its SHA-256, who read it, what was checked and how, and what was not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Referee](2026-12-15-ai-referee.md), 12-15 | the 24-page draft: `all-orders.tex` (`391e01e9…`) with `negative-all.tex` (`625286a7…`) and `positive-all.tex` (`6b1aa145…`) | correct, both the maximum with its attainment and the classification of maximizers; no issue found |

GPT 6.1 Sol read the draft line by line, with no part in writing it, then checked the ten fragile steps its review
guide names. Its expanded derivations, case index and computations are in
[2026-12-15-ai-referee/](2026-12-15-ai-referee/); the numerical checks there are supporting evidence only. No human
has reviewed the proof.

The files the report names under `../sp08-structural/` are kept byte for byte in the Lean repository's
`reviews/revisions/referee/`, with their SHA-256 sums.

Since the review the paper has gained front matter, a Lean line under each of Lemmas 2, 3 and 4, and closing
sections; its credits note now cites Holden and Sahraneshinsamani by reference; the mathematics is unchanged.

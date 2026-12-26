# TR-09 · Subquadratic overparameterization for iterative decomposition of smoothed tensors

**Ezzeri Esa** · 21 December 2026 · **Lean verified**

[Preprint](preprint.pdf) · [TeX](preprint.tex) · [Original problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/tensor-computations/TR-09/README.md) ·
[Lean repository at `c9898e4`](https://github.com/savarin/NLA-TR-09-smoothed-tensor-decomposition/tree/c9898e4531edc568fda0b044603ca318f0f9f03d)

## What is settled

Take arbitrary real $`n\times r`$ base factors with $`n\ge r+1`$, add independent $`N(0,\rho^2/n)`$ entries for any
$`\rho>0`$, and let $`T=\sum_{i=1}^r a_i\otimes b_i\otimes c_i`$. For $`r\ge2`$ the block ALS of Section 3, of width
$`11r`$ and started from a fixed axis frame with fair random signs, returns its $`11r`$ summands with zero residual
after exactly $`66r-4`$ block solves, outside one null set of draws that serves every sign string (Theorem 1, p. 1;
proof pp. 3–16). For $`r=1`$ width one and three solves suffice. Each solve is the unique minimizer of the full
squared residual over every entry of its selected columns and strictly lowers it, and every execution, failed runs
included, costs at most $`10^7(n+1)^5(r+1)^4`$ exact real operations and comparisons.

A column moving in one plane of the tensor forces other columns of its block to compensate on a third slice
(Sections 4 and 6). Two cycles return the moving factors to their start but leave the compensating columns behind
(Lemma 8, Section 5); their products sample a matrix polynomial, and the last block fits every residual slice in
their span (Lemmas 10–12, Section 7). Genericity reduces to finitely many polynomial conditions, those along the
trajectory certified by one witness input (Lemmas 13–14, Section 8). The theorem is about exact real arithmetic;
Section 10 says what it does not give. Lean checks the whole of Theorem 1.

## Evidence and source files

The written argument passed two informal AI audits; the reports are in [reviews/](reviews/README.md).

| Audit | Revision read | Scope and result |
| --- | --- | --- |
| [Referee](reviews/2026-12-15-ai-referee.md) | the source manuscript, then its revision | every line; one error, in the genericity witness; the revision changes only those lines and is correct |
| [Referee](reviews/2026-12-20-ai-referee.md) | the 17-page paper | every line; the proof, Theorem 1 against the Lean statement and the catalog's conditions are correct; no issue |

Each audit was a fresh GPT 6.1 Sol agent with no part in writing the text. The paper is written from the corrected
manuscript. Since those reviews, the paper has gained its AI disclosure and a discussion of the December preprints, and its
first further question has been narrowed to methods with unique, strictly improving solves. Theorem 1 and its
proof are unchanged. Every
revision read is kept byte for byte in the Lean repository's `reviews/revisions/`. These are informal audits under the
[catalog policy](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/682a9088485f7c080d1d9de70e72f5644421ea94/CONTRIBUTING.md#lean-verification); no external human peer review is claimed.
The Lean verification evidence is on the [TR-09 page](../../tensor-computations/TR-09/README.md#lean-proof-and-verification-evidence).

Run `latexmk -pdf preprint.tex` here with [style.sty](style.sty) and [refs.bib](refs.bib) in place. The files are
copied from the Lean repository at `c9898e4` under its Apache-2.0 [license](LICENSE).

## AI disclosure

GPT 6.3 Astra constructs the proof. GPT 6.1 Sol checks it line by line. GPT 6.1 Sol formalizes it in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has not been established.

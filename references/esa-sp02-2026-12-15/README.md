# SP-02 · A uniform angle bound at the off-diagonal perturbation threshold

**Ezzeri Esa** · 15 December 2026 · **Lean verified, affirmative**

[Paper](paper.pdf) · [TeX](paper.tex) · [Original problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/9ce314fedcf74a73e7b90248adc1af28d56243a1/eigenvalues-and-inverse-problems/SP-02/README.md) ·
[Lean repository at `7972a19`](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/tree/7972a197d4d9aab0d19fbc9789a4655f9c46e21e)

## What is settled

Theorem 1.1 (p. 1; matrices in Sections 2–6, pp. 3–17; operators in Section 7, pp. 17–20) answers the full
question. Let $`A`$ be a self-adjoint, possibly unbounded operator whose spectrum splits into closed nonempty parts
$`\sigma,\Sigma`$ at distance $`d>0`$, and let $`V`$ be bounded, self-adjoint and off-diagonal:
$`PVP=(I-P)V(I-P)=0`$. Then $`\|V\|<\sqrt3 d/2`$ implies $`\|P-Q\|\le\theta`$ for $`P=E_A(\sigma)`$ and
$`Q=E_{A+V}(O_{d/2}(\sigma))`$, where $`\theta<1`$ is one absolute constant, independent of $`A`$, $`V`$, $`d`$
and the Hilbert space. The parts may interlace, and no rank restriction is imposed. For
$`A=\mathop{\mathrm{diag}}\nolimits(0,d)`$ with both off-diagonal entries of $`V`$ equal to $`\sqrt3 d/2`$, the
eigenvalues of $`A+V`$ are $`-d/2`$ and $`3d/2`$, so $`Q=0`$ and $`\|P-Q\|=1`$: the constant $`\sqrt3/2`$ is
optimal. Theorem 8.1 (p. 20), on a limiting projection at equality, is proved in the paper only.

## Evidence and source files

The written argument passed informal AI audits; the reports are in [reviews/](reviews/README.md). Each auditor was
a fresh GPT 6.1 Sol agent with no part in writing what it checked.

| Audit | Revision read | Scope and result |
| --- | --- | --- |
| [Reader tests 1–5](reviews/2026-12-15-historical-reader-test-1.md), 14 December | five successive matrix revisions | the matrix argument; no mathematical error; two wording errors, a provenance question and missing explanations, each addressed in the next revision |
| [Operator statement review](reviews/2026-12-15-operator-statement-review.md) | `lean/Challenge.lean` | the operator statements faithfully extend the catalog question |
| [Operator assembly review](reviews/2026-12-15-operator-assembly-review.md) | 14 Lean files | correct: no gap, circular premise or unused bridge |
| [Operator paper reader test](reviews/2026-12-15-operator-paper-reader-test.md) | the final 23-page paper | correct: no gap in the paper or in any changed passage |
| [Public records audit](reviews/2026-12-15-public-records-audit.md) | the repository's factual records | correct after repairs |

The final paper here is byte for byte the revision the operator paper reader test read (TeX SHA-256 `c87c03ee…`,
PDF `88129cdd…`). Paths in the reports refer to the Lean repository, where the audited revisions and their input
records are kept under `reviews/`. These are informal audits under the
[catalog policy](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/9ce314fedcf74a73e7b90248adc1af28d56243a1/CONTRIBUTING.md#lean-verification); no external human peer review is claimed.
The Lean verification evidence is on the [SP-02 page](../../eigenvalues-and-inverse-problems/SP-02/README.md#lean-proof-and-verification-evidence).

Run `latexmk -pdf paper.tex` here; the source is self-contained. The files are copied from the Lean repository at
`7972a19` under its Apache-2.0 [license](LICENSE).

## AI disclosure

GPT 6.3 Astra constructs the proof. GPT 6.1 Sol formalizes it in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has not been established.

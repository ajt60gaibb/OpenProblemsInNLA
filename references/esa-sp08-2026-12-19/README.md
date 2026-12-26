# SP-08 · Rank-two maximizers of spectral spread on an entry interval

**Ezzeri Esa** · 19 December 2026 · **Lean verified**

[Paper](paper.pdf) · [TeX](paper.tex) · [Original problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/eigenvalues-and-inverse-problems/SP-08/README.md) ·
[Lean repository at `bd6e489`](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/tree/bd6e489b8948c6218c4b1066911751756d01cc3a)

## What is settled

Fix $`n\ge2`$ and $`-1\le a<1`$. Among real symmetric $`n\times n`$ matrices with every entry, the diagonal
included, in $`[a,1]`$, the spread is largest for the matrix of ones with a $`k\times k`$ principal block of
$`a`$'s, for every integer $`k`$ nearest to $`n/(3+a)`$ (Theorem 1, p. 2; proof pp. 2–23). Its square is

```math
\max s(A)^2=\frac{4n^2}{3+a}-(1-a)(3+a)\,\mathop{\mathrm{dist}}\nolimits\Bigl(\frac{n}{3+a},\mathbb Z\Bigr)^2 .
```

That matrix has rank two and entries in $`\{a,1\}`$, so the Fallat–Xing conjecture holds in every order. One
argument covers every order and every $`a`$, with no search: interlacing for $`-1<a\le0`$ (Section 2) and two
values of a resolvent with a finite exchange of runs for $`0<a<1`$ (Section 3). The paper also finds every
maximizer, up to simultaneous permutation and, at $`a=-1`$, diagonal sign conjugation; that classification is
proved in the paper only.

The comparisons build on S. Holden's [13 September 2026 report](../holden-continuations-2026-09-13/README.md) and
on N. Sahraneshinsamani's [Perron moment approach](https://github.com/snima/sp08-perron-moment-continuations/tree/9937d10b31801552228f964ac5ca938158b1b88c); the paper
derives every comparison it uses.

## Evidence and source files

The written argument passed an informal AI audit; the report is in [reviews/](reviews/README.md).

| Audit | Revision read | Scope and result |
| --- | --- | --- |
| [Referee](reviews/2026-12-15-ai-referee.md) | the 24-page draft | every line, and the ten steps its review guide marks as fragile; correct, with no issue |

The referee was a fresh GPT 6.1 Sol agent with no part in writing the text. Since its review the paper has gained
front matter, Lean lines and closing sections, and its credits note now cites its sources; the mathematics is
unchanged. Paths in the report refer to the Lean repository, where the revision read is kept byte for byte under
`reviews/revisions/referee/`. These are informal audits under the
[catalog policy](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/87bbfdef36b61e861e09e0b193b2d49cac9352ea/CONTRIBUTING.md#lean-verification); no external human peer review is claimed.
The Lean verification evidence is on the [SP-08 page](../../eigenvalues-and-inverse-problems/SP-08/README.md#lean-proof-and-verification-evidence).

Run `latexmk -pdf paper.tex` here with [style.sty](style.sty) and [refs.bib](refs.bib) in place. The files are
copied from the Lean repository at `bd6e489` under its Apache-2.0 [license](LICENSE).

## AI disclosure

GPT 6.3 Astra constructs the proof. GPT 6.1 Sol checks it line by line. GPT 6.1 Sol and Claude Opus 5.5 formalize it in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has not been established.

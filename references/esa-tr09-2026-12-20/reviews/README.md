# Reviews

Audits of the written proof in [preprint.tex](../preprint.tex). Each report gives its verdict first, then what was read
with its SHA-256, who read it, what was checked and how, and what was not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Referee](2026-12-15-ai-referee.md), 12-15 | the source manuscript `unique-als.md` (`7c5b5be3…`), then its revision `unique-als-v2.md` (`26b1d935…`), and the catalog question | first: one error, in the witness of the manuscript's §6.1, all else checked; addendum: correct for the revision |
| [Referee](2026-12-20-ai-referee.md), 12-20 | the 17-page paper `paper.tex` (`9bc69c88…`), the catalog question (`6c193a28…`) and `lean/Challenge.lean` (`82aa08bd…`) | correct: the proof of Theorem 1, Theorem 1 against `main_theorem` clause by clause, and every condition of the catalog question; no issue |

On 15 December 2026, five days before the paper was written, a fresh GPT 6.1 Sol session checked the source
manuscript line by line and wrote its verdict before opening the author's notes or check scripts. It found one error:
for the witness of the manuscript's §6.1 (the paper's §8.2), the matrix after the first fits is
$`R_0=A(2I-ee^\top)`$, not $`A`$ as claimed, with an exact failing instance. Everything else checked out, including
the final interpolation and the uniqueness of the joint solves; exact rational runs completed all 3, 128 and 194
solves for $`r=1,2,3`$, each ending at zero residual. The revision changes only the witness lines, replacing
$`C^\top u=2\mathbf 1`$ with $`C^\top u=\mathbf 1+e`$, which gives $`R_0=A`$; the reviewer re-checked it and
every step that depends on it, and its dated addendum finds the revision correct. Its scripts and outputs are in
[2026-12-15-ai-referee/](2026-12-15-ai-referee/), with the reviewer's own README.

On 20 December, a fresh GPT 6.1 Sol reader who took no part in writing the paper read it line by line against the
catalog question and the Lean statement, and wrote its three verdicts before opening the author's list of changes
from the manuscript; it read no other review. It re-derived the constants and the interpolation steps exactly and
replayed the algorithm, in rational arithmetic for one rank-two input (128 solves, final residual exactly zero) and
to high precision up to rank three. Its scripts and outputs are in [2026-12-20-ai-referee/](2026-12-20-ai-referee/).
The numerical runs of both audits are supporting evidence only. No human has reviewed the proof.

The revisions both audits read are kept byte for byte in the Lean repository's `reviews/revisions/`. Folder and file
names the audits mention are those they were written in; the paper was `paper.tex` until 20 December. Two machine
paths are shortened to `~`, one in the 12-20 report and one in the first line of the 12-15 `commands.txt`, whose
digest in `hashes.txt` therefore differs; outputs of a file-rule check of the author's workspace are not kept. Since those reviews, the paper has gained its AI disclosure and a discussion of the December preprints, and its
first further question has been narrowed to methods with unique, strictly improving solves. Theorem 1 and its
proof are unchanged.

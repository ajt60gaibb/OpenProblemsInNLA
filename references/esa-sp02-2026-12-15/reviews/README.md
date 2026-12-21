# Reviews

Audits of the written proof in `paper/` and of the Lean statements. Catalogs and registries ask who checked the
argument; this folder is the answer. Each record gives its verdict first, then what was read with its SHA-256, who
read it, what was checked and how, and what was not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Reader test 1](2026-12-15-historical-reader-test-1.md), 12-14 | matrix paper (`acb51080…`) | no obstruction; one support-set wording error |
| [Reader test 2](2026-12-15-historical-reader-test-2.md), 12-14 | matrix paper (`622ca62a…`) | no theorem-level gap; one wording error with an immediate repair |
| [Reader test 3](2026-12-15-historical-reader-test-3.md), 12-14 | matrix paper (`9ab853cf…`) | no mathematical error; the provenance of one inserted passage unclear |
| [Reader test 4](2026-12-15-historical-reader-test-4.md), 12-14 | matrix paper (`21e95eb1…`) | correct; all eight insertions correct |
| [Reader test 5](2026-12-15-historical-reader-test-5.md), 12-14 | matrix paper (`f5e88367…`) | no error in the changed passages; two exposition marks |
| [Operator statement review](2026-12-15-operator-statement-review.md), 12-15 | `lean/Challenge.lean` (`afb5b6c0…`) | correct: the operator statements faithfully extend the catalog |
| [Operator assembly review](2026-12-15-operator-assembly-review.md), 12-15 | 14 Lean files (`7f1c7590…`) | correct: no gap, circular premise or unused bridge |
| [Operator paper reader test](2026-12-15-operator-paper-reader-test.md), 12-15 | final 23-page paper (`c87c03ee…`) | correct: no gap in the paper or any changed passage |
| [Public records audit](2026-12-15-public-records-audit.md), 12-15 | the factual records ([inputs](records-audit-inputs.json)) | correct after repairs |

Each audit was a fresh GPT 6.1 Sol agent with no part in writing what it checked. The two operator reviews read Lean
source; the kernel checks are in the README's Verification section. The runtime told the agents only that they were
based on GPT-6, so the frozen copies and JSON input records name them "GPT-6" or "Codex"; Codex's session logs record
GPT 6.1 Sol for all nine. No human has reviewed any revision.

## What changed since the last audit

The paper is byte for byte the revision the operator paper reader test read (`c87c03ee…`). After the public records
audit, the final-check receipts were added; then the README, formalization.yaml, this index and the reader lines of
the audit records were rewritten to name the model. No audit has read those edits.

## Supporting files

The audited revisions are kept byte for byte in [revisions/](revisions/), named by SHA-256, with
[a manifest](revisions/manifest.json). The JSON files beside this index give each audit's exact inputs, the readers'
reconstructions and the exact checks behind the paper changes.

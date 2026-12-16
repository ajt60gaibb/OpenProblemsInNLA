# Reviews

Informal AI audits of the written proof in `paper/`; no human expert review is claimed.
Each audit names its verdict, source revision/hash, reviewer, checks and exclusions.

The paper before block 3 (`3013a78`) had 774 lines and 12 pages, SHA-256
`c294f12a7a560a75e05c810295365da2c9e903c1d974c0417db579ab8d3adbf3`.

| Audit | Revision read | Scope | Verdict |
| --- | --- | --- | --- |
| [AI referee][ref] | first draft, 338 lines | argument before expanded Section 3 | correct; seven fixes applied |
| [Mathematics check][math] | merged, 725 lines | every derivation, including operators | correct |
| [Reader round one][round1] | merged revision | reader-supplied steps | six passages revised |
| [Reader test 1][reader1] | round two, 778 lines | paper and ten revised passages | pass, zero marks |
| [Reader test 2][reader2] | same round two | paper and eighteen changed passages | pass, zero marks |

The mathematics checker and round-one reader were the agent that assembled the merged revision.
The two round-two reader tests were independent. Those audits covered the revisions they identify.
Round two and the paper before block 3 had identical text except for four removed `\newpage` commands.
The first referee's fixes were applied in `ff6d63f`; its first-draft hash is in that audit.

Audited snapshots are preserved byte for byte in [revisions/](revisions/):
`merged-b300f35c.tex` and `round-two-6a873d67.tex`. The first draft was not retained.

## What changed since the last audit

1. Updated the Lean scope in the introduction and the unbounded-section comment and summary:
   matrices and possibly unbounded self-adjoint operators, including sharpness and the universal PVM bound.
2. Added `\lean{...}` file references to all seven unbounded-operator steps, matching `BLUEPRINT.md`.
3. AI disclosure (2026-12-15): "Claude Opus 5.5 and GPT 6.1 Sol formalize it in Lean", naming both agents.

No mathematics or other proof text changed: after removing those scope statements, the disclosure edit,
comments and Lean annotations, the source matches `3013a78`. Check: `notes/paper-audit-3.json` (items 1-2).
The current source has 789 lines; the rebuilt PDF has 12 pages. Current TeX SHA-256:
`91dff8febffdb9f9443daafa5406a906a789103efe41512d062402258613b0ae`.
All pages were rendered and visually checked; final LaTeX has no warnings. See `notes/verification-3.md`.
These record updates were not part of the earlier informal mathematical audits.

[ref]: 2026-12-12-independent-ai-referee.md
[math]: 2026-12-13-ai-mathematics-check.md
[round1]: 2026-12-13-ai-reader-test-round-one.md
[reader1]: 2026-12-13-ai-reader-test-1.md
[reader2]: 2026-12-13-ai-reader-test-2.md

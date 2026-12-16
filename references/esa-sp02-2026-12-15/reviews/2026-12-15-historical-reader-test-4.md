# Historical mathematical reader test 4

**Verdict:** Correct written mathematics under the stated hypotheses; all eight actual C31 insertions correct; no mathematical error or blocking ambiguity.

**What was read:**
- Source: [sha256-21e95eb1c54c5e57.tex](revisions/sha256-21e95eb1c54c5e57.tex); SHA-256 `21e95eb1c54c5e57f3a95f3e8563759174faf233c177b7d00984a9f84ddfb089`.
- PDF: [sha256-afa98c185563d2ef.pdf](revisions/sha256-afa98c185563d2ef.pdf); SHA-256 `afa98c185563d2ef0afe5fd080152fa6e2b09fe5c5ec0645b030016aea9c6f45`.
- These are byte-for-byte frozen inputs, not the current paper.

**Who:** GPT 6.1 Sol read this revision independently and did not write the checked text.
Original report SHA-256: `c36cee6bde58e52993571a61ad6800868c1e3076091f67b6f2a6ad72de2d4518`. This record summarizes that report.

**What was checked, and how:**
- Entire 1432-line TeX
- All 21 PDF pages: page 1 rendered/visual, pages 2-21 extracted text
- Entire change register C01-C31, with separate checks of eight actual C31 insertions
- Written whole-paper mathematical check and R01-R04 reconstructions
- Exact rational checks of both endpoint polynomials and 16445/72, 8903/24
- Full TeX reading to disambiguate extracted PDF mathematics

**Marks at the frozen revision:**
Four nonblocking reconstructions R01-R04; N01 stale change-log scope wording.

**What was not checked:**
- No novelty/literature certification.
- No independent Lean build, kernel, or axiom verification.
- No verdict transfers to later repairs or revisions.
- No earlier drafts/reviews, live Lean, source snapshots, external sources, or other agents consulted.
- Only page one visually checked; no full-document visual certification.

**Subsequent changes outside this verdict:**
- Coordinator inserted four completions as C32 and corrected scope wording; saved repairs.diff records the source change and one layout grouping.
- Reader 4 did not independently read C32; reader 5 subsequently checked the actual four C32 insertions.

**Record boundary:** historical reader self-report, with input hashes independently rechecked on 2026-12-15.
The provenance recheck did not repeat the mathematical review or a Lean/kernel run.
The disclosure in every frozen input is preserved as historical text; it is not the current disclosure.

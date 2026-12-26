# Historical mathematical reader test 1

**Verdict:** No substantive obstruction to the open-range theorem or endpoint limit after checked reconstructions; C14 has a minor support-set wording error.

**What was read:**
- Source: [sha256-acb510808eb4f4aa.tex](revisions/sha256-acb510808eb4f4aa.tex); SHA-256 `acb510808eb4f4aa6e72108a07b5f9108a58317a348a898ff5c5fed61a39f5bc`.
- PDF: [sha256-8af257403c4ad6bd.pdf](revisions/sha256-8af257403c4ad6bd.pdf); SHA-256 `8af257403c4ad6bd789f551a821785d3273b83686f7c65cc982ed8e678acc393`.
- These are byte-for-byte frozen inputs, not the current paper.

**Who:** GPT 6.1 Sol read this revision independently and did not write the checked text.
Original report SHA-256: `a0081f8c2bd96a403aca619efb1bda0c71073f99aa36c7818b11a37d8a91f019`. This record summarizes that report.

**What was checked, and how:**
- Entire 1106-line TeX
- All 16 PDF pages as text
- PDF page 1 and diagram visually
- C01-C17 and all mathematical stages, including the then-separable operator passage and endpoint limit
- Written derivations and reconstructed domain/kernel/inequality/constant steps in marks.txt
- Exact symbolic/rational cross-checks of parameter identities, endpoint polynomials and constants; not a formal proof
- Page-one theorem/idea/picture/hand-example check

**Marks at the frozen revision:**
M01-M23 are exposition reconstruction requests with checked completions; M16 includes the minor support error, M23 typography.

**What was not checked:**
- No novelty/literature certification.
- No independent Lean build, kernel, or axiom verification.
- No verdict transfers to later repairs or revisions.
- No older manuscript/audit/review, external references or Lean files consulted.

**Subsequent changes outside this verdict:**
- Coordinator repairs C18-C25 informed by the marks; reader 1 did not independently read these later insertions.

**Record boundary:** historical reader self-report, with input hashes independently rechecked on 2026-12-15.
The provenance recheck did not repeat the mathematical review or a Lean/kernel run.
The disclosure in every frozen input is preserved as historical text; it is not the current disclosure.

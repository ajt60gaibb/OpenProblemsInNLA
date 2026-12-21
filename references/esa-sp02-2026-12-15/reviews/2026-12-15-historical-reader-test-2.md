# Historical mathematical reader test 2

**Verdict:** No theorem-level gap or incorrect constant after reconstructions; local derivative-description wording error R13/C21 has an immediate repair.

**What was read:**
- Source: [sha256-622ca62aba715586.tex](revisions/sha256-622ca62aba715586.tex); SHA-256 `622ca62aba7155864d7bef41c74294dbf04f2d6608acd720628b897e454e7708`.
- PDF: [sha256-fa0b963ac42a515b.pdf](revisions/sha256-fa0b963ac42a515b.pdf); SHA-256 `fa0b963ac42a515be7a62db3ddd9af41d21fa4656d33b56968f184b09324b2a6`.
- These are byte-for-byte frozen inputs, not the current paper.

**Who:** GPT 6.1 Sol read this revision independently and did not write the checked text.
Original report SHA-256: `e1319c40c7b54882917889719cf3ff22514282f4818118fdff533fe32d86581e`. This record summarizes that report.

**What was checked, and how:**
- Entire 1241-line TeX
- All 18 PDF pages as extracted text
- C01-C25; operator passage and endpoint limit included
- Written derivations and R01-R33 reconstructions in marks.txt
- Exact rational/symbolic polynomial, determinant, coefficient and constant checks
- Page-one source/text content check; no visual PDF layout check

**Marks at the frozen revision:**
R01-R33 exposition requests with checked reconstructions; R13 is the literal derivative-description error.

**What was not checked:**
- No novelty/literature certification.
- No independent Lean build, kernel, or axiom verification.
- No verdict transfers to later repairs or revisions.
- No older manuscript/review/live paper/source snapshot/Lean file/external literature accessed.

**Subsequent changes outside this verdict:**
- Coordinator repairs C26-C29 informed by the marks; reader 2 did not independently check the later inserted text.

**Record boundary:** historical reader self-report, with input hashes independently rechecked on 2026-12-15.
The provenance recheck did not repeat the mathematical review or a Lean/kernel run.
The disclosure in every frozen input is preserved as historical text; it is not the current disclosure.

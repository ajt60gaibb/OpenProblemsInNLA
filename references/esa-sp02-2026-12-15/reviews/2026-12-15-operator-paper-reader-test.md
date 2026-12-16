# Operator-paper mathematical reader test

**Verdict: correct.** No mathematical gap was found in the complete paper or any added or changed passage.

**What was read:**
- Source: [frozen source](revisions/sha256-c87c03ee6e8deb9d.tex), SHA-256 `c87c03ee6e8deb9dd00084e1eeb73f782c794efc2f16eb4c4b49a0beaa964674`.
- PDF: [frozen PDF](revisions/sha256-88129cdd7e5cbf55.pdf), SHA-256 `88129cdd7e5cbf551bab55eb1b9ccfbadbb7cbbf9b2837d9190f4eeb0492a9a3`.
- Complete source, all 23 PDF pages as extracted text, and the full diff from the previous 22-page reader input.
- Extracted text SHA-256: `b4e1cf451c9690f2eb9fd94c040e12a72772d6c04d6789bb3d016e349d1f017b`.
- Diff SHA-256: `6a0a9b76e0a56a5d1f96d29c816505c9d71d14e44a952aaf345b38790b16a0df`.

**Who:** GPT 6.1 Sol read the frozen revision with fresh context and did not write it.
The runtime told the reader only that it was based on GPT-6; Codex's session log records GPT 6.1 Sol.

**What was checked, and how:**
- Re-derived matrix localization, positive kernels, multiplier estimates, cancellation, tails and the uniform margin.
- Checked both C35 representation completions: real residual forms extend to complex coefficients, real Gram
  pairings preserve the inequalities and signed identity, and repeated-eigenvalue rows recover spectral masses.
- Expanded both scalar endpoint polynomials using exact rational arithmetic; both expansions match.
- Re-derived nearest-point old-labelled approximation and finite-second-moment domination.
- Checked the finite-set net, eventual exactness on x and Vx, and absence of a separability or domain-preservation premise.
- Checked the finite reducing block, unchanged complement, absent labels, unused finite cover values and common physical radius.
- Checked resolvents, algebra density, bounded continuous cutoffs and the order of limits along the net.
- Checked scalar idempotence and the identification of the full-set window from finite-set selectors, vector by vector.
- Checked the endpoint argument's countable boundary set, domain-sensitive equality pairs, branch selection,
  and strong extension; nonseparable boundary eigenspaces do not change that argument.
- Statically matched all six public statement scopes against the source at `dbc6d89`; theta precedes the Hilbert space,
  the estimates test every representing pair, and existence of both measures is separately supplied.
- Verified all 17 displayed Lean tag files exist; read key operator files; the endpoint projection remains paper only.

**What was not checked:**
- No Lean/Lake execution, Comparator or NanoDa replay; no exhaustive dependency audit.
- No literature, novelty or external provenance certification; no visual-layout certification by this reader.

**Evidence:** [detailed reconstructions](operator-paper-reconstruction.json),
[exact arithmetic and inspected-source hashes](operator-paper-exact-checks.json).
The writer separately rendered and inspected all 23 pages; LaTeX emitted no layout/reference warnings.

**Changes after this check:** the paper source/PDF remain unchanged. Solution's introductory comment was corrected
from its old matrix-only/unfinished wording; no theorem type or proof was changed by that comment correction.

The inspected pre-comment-correction Solution source is preserved as [frozen Lean input](revisions/sha256-23efc27dfd0b83af.lean).

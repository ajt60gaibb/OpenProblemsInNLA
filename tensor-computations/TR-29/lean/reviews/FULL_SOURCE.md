# TR-29 independent full-source reviews

Two independent OpenAI Codex agents reviewed the complete TR-29 proof on
7 December 2026. Both approved the corrected source at
`c4408b8bbcdf24494f8fa00330fb42159649274e`. The
[statement review](STATEMENT_BOUNDARY.md) records the separate assessment
of the original-coordinate model and frozen Challenge.

## Spectral review

The reviewer independently rebuilt all 20 Solution-side modules with
pinned Lean 4.33.1, Mathlib and LeanCert. The first fresh build found that
the original simplification in `Chart.lean` erased a local proof before
using it. The corrected chart compiled and retains the same theorem
definitions and types. The review verified the use of all ordered
coordinates, the arbitrary-decomposition-to-moments bridge, the
finite-character upper construction, the denominator clearance, the
simultaneous chart choice and the final Gram count. The argument covers
zero weights, repeated nodes and zero node coordinates.

The [independent consumer](../verification/independent-2026-12-07/spectral-consumer.lean.txt)
passed LeanCert kernel trust and proved the rank-20 specialization for
three cubic W factors. The [Challenge control](../verification/independent-2026-12-07/spectral-challenge.log)
rejected the reference placeholder, with `sorryAx` identified.

## Frames review

The reviewer independently replayed the pinned source closure and checked
the corrected chart dependency through the final theorem. The
[reviewed input hashes](../verification/independent-2026-12-07/frames-sha256sums)
match all 21 Lean files, including the rejected Challenge. The
[Solution log](../verification/independent-2026-12-07/frames-solution.log)
records the expected three foundational axioms under LeanCert kernel
trust. The [Challenge log](../verification/independent-2026-12-07/frames-challenge.log)
records rejection of `sorryAx`.

The two local reviews address proof fidelity and kernel trust. Isolated
Linux Comparator and raw-kernel verification are separate.

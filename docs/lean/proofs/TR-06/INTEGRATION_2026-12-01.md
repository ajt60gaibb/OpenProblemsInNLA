# TR-06 integration review, 1 December 2026

The October integration review excluded checkpoint `fa48059568762742b07f124c0e6ff65ef2ca212d` while it contained only supporting results. The complete source checkpoint is `ba78bccb76fe219b7686cab9bca61b845636ad7a`, and the final preservation and verification evidence was sealed at `35b0d5c87779483beaa324b1bc7af4ba9e55ca18`. This integration transfers the sealed TR-06 files and their direct source dependencies to published main at `0dfc6f3a3a27adb3ad5c99c140eb53a1ac3a1627`. [October integration review](../../campaign-2026-10-23/integration-audit/INTEGRATION_AUDIT_ROOT.md) · [Final acceptance](ACCEPTANCE_2026-10-25.md).

## Exact mathematical scope

The [canonical problem](../../../../tensor-computations/TR-06/README.md) asks for finite mean angular conditioning for every admissible order $`d\ge3`$, mode size $`n_j\ge2`$, and decomposition rank $`r\ge3`$. Its generic complex identifiability hypothesis permits a proper relative algebraic exceptional set in the complex exact-rank locus. `NLA.TR06.generic_iff_source` proves the equivalence of that condition and the principal-polynomial representation used by `NLA.Statements.TR06.Target`.

The formalized tensor space uses Euclidean entry coordinates, so its norm is the Frobenius norm. The induced volume is the Euclidean Hausdorff measure of the rank manifold dimension restricted to the smooth identifiable real locus. The chart volume theorem uses the rectangular Gram volume factor. The inverse branch is local addition inversion on the rank-one product. The derivative is the derivative of that branch composed with individual summand normalization, and the output norm is the product Frobenius norm. Source and intrinsic input laws agree after restricting to a regular set of full volume. The probability theorem establishes convergence with Gaussian density proportional to $`e^{-\|A\|_F^2/2}`$ and a positive finite normalization. [Frozen statement](../../../../lean-statements/NLA/Statements/TR06.lean) · [Exact comparison boundary](../../../../tensor-computations/TR-06/lean/Challenge.lean).

The final proof derives full-measure regularity and positive annular volume, then bounds the volume and weighted angular area of the normalized summand graph. Homogeneity and dyadic Gaussian annuli yield a finite normalized integral. The theorem has no extra regularity, graph-volume or integrability premise. [Final assembly](../../../../tensor-computations/TR-06/lean/NLA/Proofs/TR06/Final.lean) · [Source probability theorem](../../../../tensor-computations/TR-06/lean/NLA/Proofs/TR06/RetainedBoundaryMean.lean).

Comparator checks the following theorem constants against the specification, with an empty `definition_names` list and only `propext`, `Classical.choice` and `Quot.sound` permitted.

- `NLA.TR06.target`
- `NLA.TR06.finite_angular_mean_source`
- `NLA.TR06.finite_angular_mean`
- `NLA.TR06.derivativeRatio_eq_operatorNorm`
- `NLA.TR06.angularSlope_eq_chart_derivative`
- `NLA.TR06.induced_volume_chart`
- `NLA.TR06.regular_locus`
- `NLA.TR06.generic_iff_source`
- `NLA.TR06.smooth_locus_correspondence`
- `NLA.TR06.smooth_chart_is_local_addition_inverse`
- `NLA.TR06.source_model_correspondence`

The unchanged published statement and the 58 original Lean sources are bound by the receipt and source lock. The arithmetic and geometry in the added proof use the reviewed semantics throughout. The original canonical README is recoverable byte-for-byte from the pinned, tracked `ORIGINAL.md`. The formal proof and independent agent reviews preserve Matthew J. Colbrook's mathematical credit and George Stepaniants's original formalization credit. [Proof wrapper and transitive axiom commands](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/ba78bccb76fe219b7686cab9bca61b845636ad7a/tensor-computations/TR-06/lean/Solution.lean) · [Source lock](../../../../tensor-computations/TR-06/lean/proof-source-lock.json).

## Reproduction

The project pins Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and LeanCert `621a43d7cf21f87872392a01e874f2f1dbddc926`. The full transitive dependency pins are in [lake-manifest.json](../../../../tensor-computations/TR-06/lean/lake-manifest.json). To build the solution and run the supported Linux verifier, run these commands from the repository root.

```sh
(cd tensor-computations/TR-06/lean && lake build)
python3 tools/lean/validate_manifest.py tensor-computations/TR-06/lean
python3 docs/lean/proofs/TR-06/sync-canonical-proof.py
python3 tools/lean/harness.py bootstrap /tmp/nla-lean-tools
python3 tools/lean/harness.py verify tensor-computations/TR-06/lean /tmp/nla-lean-tools
```

The successful [Linux run 40050555644, job 120742137176](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/40050555644/job/120742137176) is attached to the exact pushed source commit `ba78bccb76fe219b7686cab9bca61b845636ad7a`. GitHub reports artifact `12543188710` and SHA-256 `6ccc6bb5e43b1677c5e4ff9100b8039a4480a6d9aaec8e5c9e4afb0ef2212a71`, matching the retained ZIP. The [strict artifact replay commands and raw Linux logs](verification/final-linux-ci/ba78bccb/README.md) verify 45 controls and 153 project inputs, including 144 Lean files. The aggregate historical replay additionally checks the October snapshot's canonical pages, so use the sealed October revision for that command.

The December review independently read the exact correspondence declarations, matched the public artifact digest, checked the package source lock and replayed the retained Linux receipt. The authoritative build and sandbox execution were in the recorded Linux job. [Independent October boundary approval](canonical-boundary-before-solution/INDEPENDENT_BOUNDARY_APPROVAL_2026-10-23.json) · [Independent Linux acceptance](verification/final-linux-ci/ba78bccb/INDEPENDENT_FINAL_LINUX_APPROVAL_2026-10-24.json).

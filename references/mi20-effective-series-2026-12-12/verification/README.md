# MI-20 local verification record

12 December 2026 · [Proof revision d35024e4b65b](https://github.com/spaceresearchai/OpenProblemsInNLA/tree/d35024e4b65b46294749c8af1295e0869a22bb18/references/mi20-effective-series-2026-12-12/lean) · [Independent transcription](../lean/StatementCheck.lean)

## Reproduction

From the repository root with Elan installed, run

```sh
cd references/mi20-effective-series-2026-12-12/lean
lake exe cache get
bash verify.sh --extended
lake env lean StatementCheck.lean
```

The toolchain is [Lean 4.36.0](../lean/lean-toolchain), with Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and transitive dependencies pinned in [lake-manifest.json](../lean/lake-manifest.json). The script generates an export of roughly 497 MiB locally. To retain it, set `LEE_SAVE_EXPORT` to an unused path. The default run deletes its temporary export on exit.

## Evidence and limits

- [Build and audit transcript](build-audit.txt) records a fresh local build of this reference using only the dependency cache from the earlier project. It includes the UTC start and end times, Lean version, build output, full `Audit.lean` output and the separate `StatementCheck.lean` check. All 6,928 build jobs completed. The compatibility warnings concern Lean's module system.
- [Extended verification transcript](extended-verification.txt) records the earlier `bash verify.sh --extended` run on the identical 216 Lean sources and build files. The [script](../lean/verify.sh) checks each axiom list, exports [100 declarations](../lean/Audit.lean) and their dependencies, then runs leanchecker, leanchecker-paranoid and lean4lean. Both Lean checkers accepted the export and Lean4Lean reported 64,693 checked declarations. The logs have trailing whitespace removed.
- The axiom sets of the 100 targets and the separate `CheckMI20.check` contain only `propext`, `Classical.choice` and `Quot.sound`. The separate check is outside the export. It restates the problem using the finite matrix modulus, Schatten norm, nonzero domain and grid directly.
- The checks ran locally on macOS ARM64. The repository's isolated Linux Comparator workflow covers the older registered MI-20 project. Its result does not certify this new reference. The three informal AI reviews were performed after implementation. No prior independent freeze of a challenge statement or external peer review is claimed.

## Statement correspondence

| Item | Exact scope |
| --- | --- |
| [Definitions](../lean/NLA/MI20/Definitions.lean) | Complex square matrices, positive square root of the Gram matrix and the unnormalized Schatten norm. |
| [Lee.solution](../lean/Lee.lean) | All integers $`m\ge2`$, all real $`1< p<2`$, every positive finite order and all tuples with a nonzero sum of moduli in the quotient. The least-coefficient statement covers all tuples and all real competing coefficients. |
| [Lee.logarithmic](../lean/Lee/Unrestricted.lean) | Uniform bound on the gap of the $`p`$th powers for each integer $`N\ge2`$. |
| [Lee.truncation and Lee.refutation](../lean/Lee.lean) | One-sided error after exactly $`j`$ differences and a rational counterexample for each smaller coefficient. |
| [CheckMI20.check](../lean/StatementCheck.lean) | Direct transcription of the target and proposed formula, with the three assumptions on $`m,p`$ alone. |

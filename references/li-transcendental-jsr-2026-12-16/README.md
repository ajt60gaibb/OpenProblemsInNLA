# Zecheng Li's joint spectral radius counterexamples

Zecheng Li, China University of Geosciences (Beijing), proves the joint
spectral radius of a pair of strictly positive integer matrices of order
2,239,488 is transcendental. This disproves algebraicity for rational inputs
(MF-10). Every nonempty rational matrix product has algebraic normalized
spectral radius. The same pair therefore disproves the finiteness property
for nonnegative rational inputs (MF-04).
[Preprint](https://doi.org/10.5281/zenodo.25294710) ·
[Author's proof guide](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/audit/README.md).

## Statement correspondence

- [`JSR.Paper.op00161`](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/lean/JSR/OP00161.lean#L9)
  gives a positive dimension and a nonempty finite set of nonnegative
  rational matrices. Every nonempty list of members represents a permitted
  word, with repetitions allowed and with product in order of application.
  The theorem excludes equality of its normalized spectral radius with
  the joint spectral radius. The [catalog adapter](CatalogJSRAudit.lean)
  checks the complex Euclidean norm limit and that the ordinary radius is
  the largest modulus of a complex eigenvalue.
  [MF-04 statement and evidence](../../matrix-functions-and-stability/MF-04/README.md#lean-proof-and-verification-evidence).
- [`JSR.Paper.negative`](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/lean/JSR/PaperProof.lean#L44)
  negates the assertion that every positive dimension and nonempty finite
  rational matrix set admits a nonzero polynomial over the integers
  vanishing at its joint spectral radius. The [catalog adapter](CatalogJSRAudit.lean)
  writes the statement using the limit of the maximal complex Euclidean
  operator norm roots over all words.
  [MF-10 statement and evidence](../../matrix-functions-and-stability/MF-10/README.md#lean-proof-and-verification-evidence).

The proof source is pinned to
[`393c1190f2930321c8235d31f1116fd8f1b495c8`](https://github.com/lang1lang1/transcendental-jsr/tree/393c1190f2930321c8235d31f1116fd8f1b495c8).
Both replays use Lean 4.35.0 and mathlib
[`56a005855ea17e0b0958f73ec801ae140b0a1679`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679).
The [Lake manifest](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/lake-manifest.json)
pins every Lake dependency. MF-10's target source and the dependency
manifest are byte-identical to the earlier snapshot linked from its
registry record. [MF-04 registry record](https://clopen.solutions/OP-00161/) ·
[MF-10 registry record](https://clopen.solutions/OP-00163/).

## Independent replay

In an isolated macOS arm64 checkout, Codex built the author’s Lean sources
against the pinned Mathlib cache, ran the author’s statement and dependency
audit, and compiled the catalog adapter with kernel checking enabled and
warnings treated as errors. The standalone checker replayed
`JSR.OP00161` from an empty kernel environment, including its imported
`JSR.PaperProof` module. Both targets and all three adapter theorems
depend only on `propext`, `Classical.choice`, and `Quot.sound`.
The [26 December 2026 log](replay-2026-12-26.log) records the results and
source hashes.

To reproduce, check out the pinned revision, use its declared toolchain,
and copy the adapter to the checkout root as `CatalogJSRAudit.lean`.
Run from that root.

```sh
set -e
lake exe cache get
lake build
lake env lean -Ddebug.skipKernelTC=false \
  -o .lake/build/lib/lean/Referee.olean lean/Referee.lean
lake env lean -Ddebug.skipKernelTC=false -DwarningAsError=true CatalogJSRAudit.lean
lake env leanchecker --fresh -v JSR.OP00161
```

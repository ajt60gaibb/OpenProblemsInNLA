# SP-08 certificate replay, 7 December 2026

Independent Codex AI-agent review of Oscar López-Alfonso’s two preprints and the
archives supplied in [issue #421](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/421).
The original SP-08 statement asks for a rank-two maximizer over the full symmetric
entry interval. Both papers use that model, with the diagonal entries free.

## Small orders

[Theorem 1.2, version 14](https://doi.org/10.5281/zenodo.24712110) gives the
maximum over orders 8 through 20 for every parameter in the original interval.
Its classification for parameters above −1 and the endpoint case are stated
separately. The PDF SHA-256 is
`2e64e6a68da518b7a2bfc5f9005ca9b521aa7faa265c9856e2039ae105f6f11a`.

The [reproduction archive](https://doi.org/10.5281/zenodo.24046877) has SHA-256
`f060d7da40d022e37e0e1273aa497f98c118a8af163fe7d3fe29604bab521932`.
All 998 internal file checksums matched. The archive’s positive and negative
catalog and chunk commands regenerated the catalogs and exact per-matrix checks
for orders 8 through 14. The symbolic unequal-block cases were also checked.
For all orders 8 through 20, a separate run-level recurrence matched the archived
reduced-word counts, all 11,380 rational filter certificates passed, and the
586 archived chunk reports covered every stated mask index. The individual
matrix comparisons for orders 15 through 20 were not rerun.

## Large orders

[Theorem 1.1](https://doi.org/10.5281/zenodo.24731131) classifies maximizers for
positive parameters through 0.86 and orders at least 21. Corollary 1.2 extends
the value of the maximum to zero. The PDF SHA-256 is
`a0571db2b973c0977c501e5773ae9e9c0e4ec7e20b2ffffa5ad9cfb884dafd26`.

The [version 1.1.1 certificate archive](https://doi.org/10.5281/zenodo.24730366)
has SHA-256 `73475cfd93c54df3b5981f99e49bdb6d09ddf6c499c290d89dd71dec27e481d9`.
All 171 internal file checksums matched. The independent replay used Python
3.13, NumPy 2.5.5, python-flint 0.9.0, and SymPy 1.14.0. The archive’s
`verifica_C1_C3a_arb.py`, `verifica_C2_arb.py listas 0 86`, and all 86 slabs of
`verifica_C3_arb.py` passed. All 922 local pieces and all 7,826,054 boxes passed.
The binary-rational slab endpoints form a contiguous cover of the exact interval
from 0 to 43/50. The aggregate SHA-256 of the 86 per-slab data hashes is
`8cdec450a5669cf601f54270fd71aafaeb875379bd542cd9f21e84dc75f136bb`.
The 120 checks in `identidades_a_general.py` also passed.

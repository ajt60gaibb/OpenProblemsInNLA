# Pinned upstream proofs

The `OAI/` sources are the required transitive local imports from the
[OpenAI math repository](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean).
They are distributed under `LICENSE`.

The `AlgebraicComplexity/` sources come from Thomas Dybdahl Ahle's
[matrix multiplication repository](https://github.com/thomasahle/matrix-multiplication/tree/d3fece88a24d632dc4dd5f1c53102e68cac4e381).
They are distributed under `LICENSE-AHLE`. The source lock and compatibility
notes record any changes needed to compile those sources against the pinned
Lean 4.34.1 environment.

OpenAI Codex agents wrote the rank-rate and exponent bridges and the
proof for the original six-term tensor. The proof extends the existing
equal-type extraction formalization to keep the source asymptotic rank
on the right of the asymptotic sum inequality. It applies the verified
square exponent result through a finite-coordinate comparison.

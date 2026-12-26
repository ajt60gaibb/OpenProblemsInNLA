# Pinned upstream proof

The `OAI/` sources come unchanged from OpenAI's [math repository at
`92b516ef`](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean).
They are the transitive local imports of `ExactExponent.lean` and
`RankLimit.lean`. The upstream license is included in `LICENSE`. The
`ac05-source-lock.json` records the SHA-256 of each retained source.

The catalog bridge was written with OpenAI Codex assistance. Its two external
mathematical inputs are the upstream square exponent theorem and its limit
of exact grouped-power tensor ranks. The local proof checks the finite
counterexample against the original formulation of Strassen's conjecture.

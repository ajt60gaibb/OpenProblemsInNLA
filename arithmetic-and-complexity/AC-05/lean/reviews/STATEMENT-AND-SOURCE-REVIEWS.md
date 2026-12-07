# Independent statement and source review

Both reviewers are independent OpenAI Codex AI agents. This record covers
correspondence of the mathematical statement and proof structure. The
mechanical verification is recorded separately.

## Tensor reviewer

Approved the original statement correspondence and proof structure. A
positive finite coordinate type encodes exactly a positive common
factor size. The three flattenings put the selected mode on rows.
Invertibility of all three coordinate matrices expresses independent basis
changes. Each selected witness column is the appropriate coordinate
vector, and the integer labels are injective and cancel on the support.
The witness agrees definitionally with `matrixTensor ℂ 2 2 2` at the
upstream revision. The proof applies the actual grouped-power rank limit
and uses uniqueness of real limits to rule out four.

## Spectral reviewer

Approved the original statement correspondence and proof structure. Checked
that `tensorRank` is the minimum of finite coefficientwise pure-tensor
expansions over `ℂ`, that the powers use separately grouped word indices,
and that the upstream square-rank theorem uses the same field and model.
Checked the selected columns in all three flattenings and the values of
the three injective labels. Confirmed `not_originalConjecture` refutes the
whole universal statement and uses no added hypotheses.

## Reviewed sources

- Canonical statement on published base `0dfc6f3a`.
- `NUMERICAL_TARGETS.md` SHA-256 `55927e1cdecb212994bcb53c803473072b99feb8788e875d5c11ad5727de583d`.
- `Coordinates.lean` SHA-256 `11f1da80d0a459619ad9df2880160343042c0c8052c9185daada806393d63f89`.
- `Target.lean` SHA-256 `1824f0b03543dcd1e41563855297584e3552b3aef87317577f99e55589da4d0d`.
- `Challenge.lean` SHA-256 `c06a23db017d62f473f8f2c9d9befd004650a3643356802cb65c067e2c028103`.
- `Solution.lean` SHA-256 `240eee3e88ff8382fc9a1704b5b0dd34970b7b51ed9f0869ae33edc0d260b7b5`.
- OpenAI `ExactExponent`, `SquareExponent`, and `RankLimit` at the [locked upstream revision](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/SpectralBooks).

# Independent informal review of the MI-09 Frobenius bounds

Codex review, 13 December 2026. The submission is version 1.0 of mgucs's
*Frobenius bounds for the arithmetic symmetric modulus* at commit
`b63a3929df302705923bd11b81c04a3a94a4d728`. The author's disclosure
credits ChatGPT and OpenAI Codex. [Issue #441](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/441) ·
[Pinned manuscript and verification sources](https://github.com/mgucs/symmetric-modulus/tree/b63a3929df302705923bd11b81c04a3a94a4d728).

## Written proof

The review checked the reduction from sums of complex matrices to the
positive block factorization, including the singular compression for the
strict fixed-dimension upper bound. For the sharp dimension-three result,
it checked the determinant constraint and weighted inequality for four
vectors, then traced the scalar upper bounds, endpoint interpolation, and
recursive coverage to the interval verifier. Continuity gives the upper
bound for singular sums, and the earlier three-dimensional example attains
equality. The review also checked both weighted-shift examples and the
first-order increase in Proposition 4, which strictly improves the December 1
lower curve in dimensions at least five.

Carptopus's Theorem 1.3 gives a separate proof for sums of rank at most two
in ambient dimension at least three, with the same sharp constant. The
dimension-three full-rank case is the new step in the mgucs submission.
[Carptopus's pinned manuscript, §6](https://github.com/Carptopus/MathExplore-Notes/blob/c133e6ffda7bf652e375a43bce77b09a5e35e7cb/research/arithmetic-symmetric-modulus-low-rank-phase-diagram/manuscript.md#6-rank-two-compression-and-the-exact-frobenius-constant).

## Earlier and concurrent results

The December 14 literature check found that Yi Yu's November 29 preprint
already gave a larger dimension-four example, with squared quotient
`2925/2693` compared with `3233/2977` in this submission. Yu also gave the
stronger uniform upper bound `419/400`, compared with $`\sqrt{10}/3`$.
Yu's dimension-four exact formula applies to weighted-permutation totals,
and his dimension-three analysis leaves the general full-rank case open.
The size-six squared quotient in this submission, `11111121/10221605`,
exceeds Yu's `28756728/26455153`.
[Yu, Sections 3–4](https://github.com/yy5652-hash/open-research-notes-2026/blob/25e6a067f1ce82066b5d09dcb91c142690645d0f/frobenius_triangle/README.md) ·
[Yu, dated deposit](https://doi.org/10.5281/zenodo.24658455).

Petkov's concurrent Theorem 4.3(i) also obtains a strict improvement
over the December 1 lower curve with two summands in dimension five via an
explicit perturbation of the weighted-shift family. Zero padding extends
the improvement to larger sizes. [Petkov, Theorem 4.3](https://hexagonmath.org/pdf/2612.01739v1#page=10).

## Reproduction

From the pinned source checkout, the review ran the following commands.
The C++ build used Apple Clang 21.0.0 on arm64, with signed-overflow traps
and an undefined-behavior sanitizer.

```sh
python3 checks/check_bounds.py
clang++ -std=c++17 -O3 -ftrapv -fsanitize=undefined -fno-sanitize-recover=all \
  checks/verify_S3.cpp -o verify_S3
./verify_S3
```

The Python check passed and reproduced the polynomial coefficient minima
`1600, 1600, 571, 4739` and the two squared ratios `3233/2977` and
`11111121/10221605`. A separate exact-arithmetic calculation reproduced
these values. The C++ run certified 2,796 of 5,591 visited outer boxes
and matched the reported 57,103,022 inner calls, including retries. The
review supports recording the exact dimension-three constant and the
companion bounds as further partial results. The sharp dimension-three
upper bound uses interval arithmetic.

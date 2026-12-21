# RA-01 · Independent re-derivation

Written on 12 December 2026 by a **Claude AI agent** given no prior context.
The reviewer independently re-derived the [written proof](reviewed/RA-01.tex), checked its scope
against the original question and ran separate numerical checks. The reviewer consulted the
author-commissioned review only after reaching a conclusion and reported agreement.

## RA-01 report, reproduced verbatim

```text
RA-01 (universal constant C = 19 for RPCholesky): COMPLETE AND CORRECT as checked.
- Scope matches the README problem statement exactly: complex Hermitian PSD A, every n, every 1 <= r <= n, every
  0 < eps < 1, the stated pivot law and update, k = min{n, ceil(19r/eps)}; rank A <= r covered.
- Chain checked step by step: (occ) mu(S)^2 <= 4^(r-1) det M_S prod (M_S)_jj (Sec 1); det M_S <= e^r nu(S) and
  tr((B0)_SS^-1 M_S) <= r (Sec 2); sum_S prod (M_S)_ii <= (8e^2)^r (Sec 3, via log E_P F >= E_Q log F - KL(Q||P)
  with one Gaussian g ~ CN(0, B0) and per-set Q; summing is linearity, no cross-set correlation assumed); Sec 4
  drift, contraction and 10r + ceil(9r/eps) <= ceil(19r/eps).
- Numerics: exact enumeration of all pivot orders for 160 random real/complex PSD matrices (n <= 6, r <= 4); every
  inequality held; one apparent violation was float error (60-digit recomputation: -0.037).
- Terse but valid: line 160 (e_(r+j)/e_r <= tau^j/j! by an injection), line 134 (E log Exp(1) = -gamma >= -1).
```

## Scope and provenance

This is the complete RA-01 section of a two-problem audit. The line numbers refer to the
[audited source](reviewed/RA-01.tex#L1-L183). The notation “occ” names its occupation inequality.
The computations are reported spot checks. The temporary scripts were not part of this submission.
The written derivation is the basis of the review. The review did not assess novelty or verify Lean.

Original combined report SHA-256 was `7847c781a51d11a49f16a5aa09e685af6b38f734e2b50b4bae0d8753ae51d1bd`.

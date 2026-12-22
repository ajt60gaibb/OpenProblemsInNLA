# TR-09 · Referee's checks

Scripts and outputs of the [referee review](../2026-12-20-ai-referee.md), byte for byte as the referee left them.

- `checks.py`, `checks-output.txt`: exact rational and high-precision checks of the constants, the projection and
  cycle identities, the schedule for ranks 1 to 100, the rank-one example, interpolation ranks at ranks 2 to 4,
  and replays of the algorithm up to rank three.
- `exact-runner.py`, `exact-runner-output.txt`: the algorithm on one rank-two input at n = 3 in exact rational
  arithmetic, from the tensor and the prescribed start alone: 128 strictly improving solves, final residual zero.

`exact-runner.py` imports its schedule and constants from `checks.py`. Both need Python 3; `checks.py` also needs
`mpmath` and `sympy`. Evidence only: the proof is the paper's, and the Lean's.

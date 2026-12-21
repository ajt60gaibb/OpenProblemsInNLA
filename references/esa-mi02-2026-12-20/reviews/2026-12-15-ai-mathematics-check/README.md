# MI-02 targeted audit

`report.md` contains the independent verdict, derivations, and comparison with the earlier review.
`check.py` tests the intermediate matrix statements; `high_precision.py` checks delicate cases.
Scripts save numerical summaries and exact floating-point inputs here as JSON or text, never as `.log` files.
Run from this folder with `PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 python3 check.py`.
The proof and catalog are read-only; this folder is the only output destination.

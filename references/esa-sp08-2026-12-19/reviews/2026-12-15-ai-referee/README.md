# Independent review of the all-order SP-08 draft

Read [report.md](report.md) for the verdict, scope, issues and line-by-line audit record.
See [details.md](details.md) for expanded derivations and case coverage.
The reviewed sources remain unchanged in `../sp08-structural/`.

Independent computations are in [check_review.py](check_review.py), with raw output in
[check_review.out](check_review.out). Run `python3 -I check_review.py` from this folder.
Numerical checks are supporting evidence only, not a proof or a certificate.

Supplementary exact arithmetic for the expanded derivations is in
[details_checks.py](details_checks.py), with [raw output](details_checks.out).
The review is filed and paused at the user's request. Both verdicts remain **correct**.

#!/usr/bin/env python3
"""Replay the independent implementation for every allowed sign choice at r=2.

Use python3 -B -I so importing the adjacent checker leaves no cache folder.
The generic A,B,C are exactly those printed in rational-r2-output.txt.
"""

import contextlib
import importlib.util
import io
import json
from pathlib import Path
from types import SimpleNamespace

spec = importlib.util.spec_from_file_location("independent_check", Path(__file__).with_name("independent_check.py"))
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

for mask in range(64):
    args = SimpleNamespace(mode="modular", prime=1000000007, rank=2, dimension=3,
                           sign_mask=mask, max_blocks=0, input="generic")
    captured = io.StringIO()
    with contextlib.redirect_stdout(captured):
        checker.run(args)
    lines = captured.getvalue().splitlines()
    result = json.loads(lines[-1])
    assert result["completed_blocks"] == 128
    assert result["strict_changes"] == 128
    assert result["exact_zero_residual"]
    result["sign_mask"] = mask
    print(json.dumps(result, sort_keys=True), flush=True)
print("All 64 sign choices completed; arithmetic was modulo 1000000007, not real arithmetic.")

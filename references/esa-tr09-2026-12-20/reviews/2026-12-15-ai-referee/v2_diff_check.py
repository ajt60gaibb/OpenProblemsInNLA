#!/usr/bin/env python3
"""Verify the v2 diff against the exact source of the original review."""

import difflib
import hashlib
from pathlib import Path

source = Path(__file__).resolve().parent.parent / "tr09-check"
old = (source / "unique-als.md").read_bytes()
new = (source / "unique-als-v2.md").read_bytes()
old_hash = hashlib.sha256(old).hexdigest()
new_hash = hashlib.sha256(new).hexdigest()
assert old_hash == "7c5b5be319e08cf593a3182bbf95b2623a2d4299bac989df87deded1cd5875c2"
assert new_hash == "26b1d935302d1bb19c509f22afa0d2aa5c9692c73e5a9dd4d1eb10685ccf6c69"
old_lines, new_lines = old.splitlines(keepends=True), new.splitlines(keepends=True)
ops = difflib.SequenceMatcher(None, old_lines, new_lines, autojunk=False).get_opcodes()
changed = [op for op in ops if op[0] != "equal"]
expected = [("insert", 1, 1, 1, 6), ("replace", 392, 393, 397, 398),
            ("replace", 397, 399, 402, 408)]
assert changed == expected, changed
equal_count = sum(i2 - i1 for tag, i1, i2, j1, j2 in ops if tag == "equal")
print("Original SHA-256:", old_hash)
print("V2 SHA-256:", new_hash)
print("Original lines:", len(old_lines), "V2 lines:", len(new_lines))
print("Changed opcodes, zero-based half-open line indices:", changed)
print("Original lines preserved byte for byte:", equal_count)
print("No changes outside the five-line top note, original line 393, and original lines 398-399.")
print()
print("".join(difflib.unified_diff(old.decode().splitlines(keepends=True),
                                   new.decode().splitlines(keepends=True),
                                   fromfile="unique-als.md", tofile="unique-als-v2.md")), end="")

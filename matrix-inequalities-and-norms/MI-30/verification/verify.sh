#!/usr/bin/env bash
set -euo pipefail

audit_dir=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Pass the path to the pinned research/wishart directory}"

revision=4b455f80df437627864bbf3b44ccd44e03a92de8
test "$(git rev-parse HEAD)" = "$revision"
test -z "$(git status --porcelain --untracked-files=no -- .)"
printf 'Verification started at %s\n' "$(date -u +%FT%TZ)"
uname -sm
printf 'Wishart source: %s\n' "$revision"
lean_prefix=$(lean --print-prefix)
"$lean_prefix/bin/lean" --version

lean_path=$(python3 - <<'PY'
import json
import os
import subprocess
import sys
from pathlib import Path

manifest = json.loads(Path("lake-manifest.json").read_text())
paths = [Path(".lake/build/lib/lean").absolute()]
for package in manifest["packages"]:
    path = Path(manifest["packagesDir"]) / package["name"]
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    changes = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=path, text=True
    )
    if revision != package["rev"] or changes:
        raise SystemExit(f"Dependency pin or source mismatch: {package['name']}")
    print(f"{package['name']}: {revision}", file=sys.stderr)
    paths.append((path / ".lake/build/lib/lean").absolute())
print(os.pathsep.join(map(str, paths)))
PY
)

printf '%s\n' '$ lake build +wishart.verified.core05'
lake build +wishart.verified.core05

# Use the toolchain and library paths from the pinned checkout for both checks.
export LEAN_SYSROOT="$lean_prefix"
export LEAN_PATH="$lean_path"
export PATH="$lean_prefix/bin:$PATH"
printf '%s\n' '$ LEAN_NUM_THREADS=1 leanchecker -v wishart.verified.core05'
LEAN_NUM_THREADS=1 leanchecker -v wishart.verified.core05
printf '%s\n' '$ lean -j1 -Ddebug.skipKernelTC=false -DwarningAsError=true …/VerifyMI30.lean'
axioms=$(lean -j1 -Ddebug.skipKernelTC=false -DwarningAsError=true \
    "$audit_dir/VerifyMI30.lean" 2>&1) || {
    printf '%s\n' "$axioms" >&2
    exit 1
}
printf '%s\n' "$axioms"

python3 - "$axioms" <<'PY'
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem in ("WishartVerification.theorem_1_1", "MI30.inequality"):
    report = re.search(rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$", sys.argv[1], re.M)
    if not report or set(report[1].split(", ")) != allowed:
        raise SystemExit(f"Unexpected axiom report for {theorem}")
PY

test -z "$(git status --porcelain --untracked-files=no -- .)"
printf 'MI-30 verification passed at %s\n' "$(date -u +%FT%TZ)"

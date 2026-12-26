#!/usr/bin/env python3
"""Replay the exact TR-28 proof from fresh project objects and pinned dependency caches."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

PROJECT = Path(__file__).resolve().parent
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
UPSTREAM_MODULES = ("Definitions", "Statement", "Counting", "LinearCount", "Isolation", "Density")
PROJECT_MODULES = (
    "Target", "Restriction", "Coordinate", "WordEntropy", "DiagonalDimension", "Upper",
    "Power", "Limits", "TwoMode", "FiberEntropy", "BalancedType", "ZeroSum", "DickeSupport",
    "FixedFiber", "DickeEntropy", "AverageFree", "Hash", "AverageFreeMod", "RankTransfer",
    "HashRank", "Edges", "CollisionGeometry", "PartnerCount", "Isolate", "FiniteLower", "HashLimit",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    lean = args.lean.resolve()
    output = args.output.resolve()
    output.mkdir()
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    if LEAN_REV not in version:
        raise SystemExit(f"Unexpected Lean compiler revision in {version}")
    results = {"lean": version, "dependencies": {}, "sha256": {}}

    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    caches = []
    for dependency in manifest["packages"]:
        name = dependency["name"]
        path = (args.packages / name).resolve()
        revision = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        changed = subprocess.check_output(["git", "-C", path, "status", "--porcelain", "-uno"], text=True)
        if revision != dependency["rev"] or changed:
            raise SystemExit(f"Dependency revision or tracked cleanliness differs for {name}")
        cache = path / ".lake/build/lib/lean"
        if cache.is_dir():
            caches.append(cache)
        results["dependencies"][name] = revision

    sources = [Path("TR28") / f"{name}.lean" for name in UPSTREAM_MODULES]
    sources += [Path("NLA/TR28") / f"{name}.lean" for name in PROJECT_MODULES]
    sources += [Path("Challenge.lean"), Path("Solution.lean")]
    config = [
        "ORIGINAL.md", "NUMERICAL_TARGETS.md", "TR28/LICENSE", "comparator.json",
        "lakefile.toml", "lake-manifest.json", "lean-toolchain", "reproduce.py",
    ]
    assert {p.relative_to(PROJECT) for p in (PROJECT / "NLA").rglob("*.lean")} == {
        p for p in sources if p.parts[0] == "NLA"
    }
    assert {p.relative_to(PROJECT) for p in (PROJECT / "TR28").rglob("*.lean")} == {
        p for p in sources if p.parts[0] == "TR28"
    }
    results["sha256"] = {str(p): hashlib.sha256((PROJECT / p).read_bytes()).hexdigest()
                         for p in sorted(sources + list(map(Path, config)))}
    env["LEAN_PATH"] = os.pathsep.join(map(str, [output, *caches]))

    def run(source, extra=(), *, reject=False):
        proc = subprocess.run([lean, *extra, source], cwd=PROJECT, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        name = str(source).replace("/", "_") if not source.is_absolute() else source.name
        (output / f"{name}.log").write_text(proc.stdout)
        if reject:
            if proc.returncode == 0 or "sorryAx" not in proc.stdout:
                raise SystemExit(f"Expected rejection of the Challenge theorem in {source}")
        elif proc.returncode != 0:
            raise SystemExit(f"Compilation failed for {source}\n{proc.stdout}")

    for source in sources:
        obj = output / source.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(source, ("-o", obj))

    for module in ("Solution", "Challenge"):
        audit = output / f"Audit{module}.lean"
        audit.write_text(
            f"import {module}\nimport LeanCert.Tactic.Verification\n"
            'set_option leancert.trust "kernel"\n'
            "#assert_trust kernel NLA.TR28.target\n#print axioms NLA.TR28.target\n"
        )
        run(audit, reject=module == "Challenge")
    results["checks"] = {"source_build": "pass", "solution_kernel_trust": "pass",
                         "challenge_rejects_sorryAx": "pass"}
    (output / "result.json").write_text(json.dumps(results, indent=2) + "\n")
    print(f"Verified all {len(sources)} frozen modules locally. Evidence: {output / 'result.json'}")


if __name__ == "__main__":
    main()

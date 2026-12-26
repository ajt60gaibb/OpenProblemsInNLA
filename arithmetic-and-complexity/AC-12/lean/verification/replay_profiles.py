"""Kernel-check the published terminal profile data. Run in a Lake environment."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

PROFILE_SHA256 = "9d4f210e19a5e0fbe3dd5475c17eddc4ed9680e4eb1d32cb5b37f021fae5fb8b"
PROFILE_COUNT = 34_099
COFACTOR_COUNT = 11
SCALE = 128
TARGET = 2_029_568
BATCH_SIZE = 256


def read_profiles(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != PROFILE_SHA256:
        raise ValueError("profile file does not match the exact published replay")
    profiles = [tuple(map(int, row.split())) for row in data.splitlines()]
    if len(profiles) != PROFILE_COUNT:
        raise ValueError(f"incorrect profile count: {len(profiles)}")
    for profile in profiles:
        if len(profile) != COFACTOR_COUNT or any(x < 0 or x % SCALE for x in profile):
            raise ValueError(f"invalid cofactor profile: {profile}")
    return [tuple(x // SCALE for x in profile) for profile in profiles]


def write_batch(directory, batch_number, profiles):
    rows = ",\n  ".join("[" + ", ".join(map(str, row)) + "]" for row in profiles)
    source = f"""import NLA.AC12.ProfileChecker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def profiles : List (List ℕ) := [
  {rows}]

theorem noProfileHasTarget :
    profiles.all (fun a => !NLA.AC12.checkProfile a {TARGET // SCALE}) = true := by
  decide +kernel

#print axioms noProfileHasTarget
"""
    batch = directory / f"Batch{batch_number:03}.lean"
    batch.write_text(source, encoding="utf-8")
    return batch


def check_batch(lean, batch):
    result = subprocess.run(
        [lean, batch.name], cwd=batch.parent, text=True, capture_output=True, check=False
    )
    expected = "'noProfileHasTarget' depends on axioms: [propext]"
    if result.returncode or result.stdout.strip() != expected or result.stderr.strip():
        raise RuntimeError(f"{batch.name}: {result.stdout}\n{result.stderr}")
    return f"{batch.name}: {expected}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profiles", type=Path)
    parser.add_argument("--lean", default="lean", help="path to the pinned Lean executable")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    profiles = read_profiles(args.profiles)
    with TemporaryDirectory(prefix="ac12-terminal-profiles-") as scratch:
        directory = Path(scratch)
        batches = [
            write_batch(directory, start // BATCH_SIZE, profiles[start : start + BATCH_SIZE])
            for start in range(0, len(profiles), BATCH_SIZE)
        ]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for result in pool.map(lambda batch: check_batch(args.lean, batch), batches):
                print(result, flush=True)
    print(f"PASS: {len(profiles)} profiles in {len(batches)} kernel-checked batches.")


if __name__ == "__main__":
    main()

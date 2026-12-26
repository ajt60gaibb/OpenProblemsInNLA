#!/usr/bin/env python3
"""Check the two pinned source closures in the AC-04 project."""

import json
from pathlib import Path

from ac05_source_lock import (PINNED_REPOSITORY as OPENAI_REPOSITORY,
                             PINNED_REVISION as OPENAI_REVISION,
                             PINNED_LICENSE_SHA256 as OPENAI_LICENSE_SHA256,
                             sha256, unique_pairs, validate_license, validate_source_tree)


AHLE_REPOSITORY = "https://github.com/thomasahle/matrix-multiplication"
AHLE_REVISION = "d3fece88a24d632dc4dd5f1c53102e68cac4e381"
OPENAI_SOURCES_SHA256 = "0dbb0aacc52b67d263b8b3cb5014ead066d7706f826d511bc37ad0685b05777b"
# The 95-module closure includes the three recorded Lean 4.34.1 proof ports.
AHLE_SOURCES_SHA256 = "2c72b45a085e1e5c5d434b765f57bf1c5f5d48f85ef63dbdf4963fe6aa91f212"
AHLE_LICENSE_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
AHLE_PORT_SHA256 = "2c349faa32b97f48e39562af8f72f8bc2143e2c14ccfc979d1a373a3e522e704"


def validate_ac04_source_lock(project: Path) -> None:
    lockfile = project / "ac04-source-lock.json"
    if lockfile.is_symlink() or not lockfile.is_file():
        raise ValueError("AC-04 source lock is absent or is a symlink")
    lock = json.loads(lockfile.read_text(), object_pairs_hook=lambda pairs: unique_pairs(pairs, "AC-04"))
    if not isinstance(lock, dict) or set(lock) != {"openai", "ahle"}:
        raise ValueError("AC-04 source lock must specify both upstream closures")
    for name, repository, revision, directory, source_digest, license_name, license_digest in (
        ("openai", OPENAI_REPOSITORY, OPENAI_REVISION, "OAI", OPENAI_SOURCES_SHA256,
         "LICENSE", OPENAI_LICENSE_SHA256),
        ("ahle", AHLE_REPOSITORY, AHLE_REVISION, "AlgebraicComplexity", AHLE_SOURCES_SHA256,
         "LICENSE-AHLE", AHLE_LICENSE_SHA256),
    ):
        upstream = lock[name]
        if (not isinstance(upstream, dict) or set(upstream) != {"repository", "revision", "sources"}
                or upstream["repository"] != repository or upstream["revision"] != revision):
            raise ValueError(f"AC-04 source lock does not specify the pinned {name} revision")
        validate_source_tree(project, directory, upstream["sources"], source_digest, "AC-04")
        validate_license(project / license_name, license_digest, "AC-04")
    patch = project / "ahle-lean-434-port.patch"
    if patch.is_symlink() or not patch.is_file() or sha256(patch.read_bytes()) != AHLE_PORT_SHA256:
        raise ValueError("AC-04 recorded Lean 4.34.1 compatibility patch is absent or changed")

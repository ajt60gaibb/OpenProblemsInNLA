#!/usr/bin/env python3
"""Check the pinned OpenAI source closure used by AC-05."""

import hashlib
import json
from pathlib import Path


PINNED_REPOSITORY = "https://github.com/openai/math"
PINNED_REVISION = "92b516ef8e2abf66c3db7aa31438d3010bc7956f"
# Transitive OAI imports of the sealed ExactExponent and RankLimit modules.
PINNED_SOURCES_SHA256 = "33b3d569fb5fd1036fd7976b23831b15f9972d75e9fe4a05b8eada3127070600"
PINNED_LICENSE_SHA256 = "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate AC-05 source-lock key: {key}")
        result[key] = value
    return result


def validate_ac05_source_lock(project: Path) -> None:
    lockfile = project / "ac05-source-lock.json"
    if lockfile.is_symlink() or not lockfile.is_file():
        raise ValueError("AC-05 source lock is absent or is a symlink")
    lock = json.loads(lockfile.read_text(), object_pairs_hook=unique_pairs)
    if (not isinstance(lock, dict) or set(lock) != {"repository", "revision", "sources"}
            or lock["repository"] != PINNED_REPOSITORY or lock["revision"] != PINNED_REVISION):
        raise ValueError("AC-05 source lock does not specify the pinned upstream revision")
    sources = lock["sources"]
    normalized = json.dumps(sources, sort_keys=True, separators=(",", ":")).encode()
    if not isinstance(sources, dict) or sha256(normalized) != PINNED_SOURCES_SHA256:
        raise ValueError("AC-05 source lock does not match the pinned upstream closure")

    directory = project / "OAI"
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError("AC-05 upstream source directory is absent or is a symlink")
    actual = set()
    for path in directory.rglob("*"):
        name = path.relative_to(project).as_posix()
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise ValueError(f"AC-05 upstream source is not an ordinary entry: {name}")
        if path.is_file():
            if name not in sources or sha256(path.read_bytes()) != sources[name]:
                raise ValueError(f"AC-05 upstream source is unexpected or changed: {name}")
            actual.add(name)
    if actual != sources.keys():
        raise ValueError("AC-05 upstream source closure is missing files")

    license_file = project / "LICENSE"
    if (license_file.is_symlink() or not license_file.is_file()
            or sha256(license_file.read_bytes()) != PINNED_LICENSE_SHA256):
        raise ValueError("AC-05 upstream Apache-2.0 license is absent or changed")

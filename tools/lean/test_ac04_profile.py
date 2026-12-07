"""Verify AC-04's separate provenance and theorem selection on small fixtures."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import ac04_source_lock as source_lock
from ac05_source_lock import sha256
import harness


class AC04ProfileTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.project = Path(self.temporary.name).resolve()
        self.lockfile = self.project / "ac04-source-lock.json"
        self.lock = {}
        for name, folder, license_name, repository, revision, prefix in (
            ("openai", "OAI", "LICENSE", source_lock.OPENAI_REPOSITORY, source_lock.OPENAI_REVISION, "OPENAI"),
            ("ahle", "AlgebraicComplexity", "LICENSE-AHLE", source_lock.AHLE_REPOSITORY, source_lock.AHLE_REVISION, "AHLE"),
        ):
            module = self.project / folder / "Example.lean"
            module.parent.mkdir()
            module.write_text(f"{name} input")
            license_file = self.project / license_name
            license_file.write_text(f"{name} license")
            sources = {f"{folder}/Example.lean": sha256(module.read_bytes())}
            digest = sha256(json.dumps(sources, sort_keys=True, separators=(",", ":")).encode())
            self.lock[name] = {"repository": repository, "revision": revision, "sources": sources}
            self.enterContext(patch.object(source_lock, f"{prefix}_SOURCES_SHA256", digest))
            self.enterContext(patch.object(source_lock, f"{prefix}_LICENSE_SHA256", sha256(license_file.read_bytes())))
        self.lockfile.write_text(json.dumps(self.lock))
        self.port = self.project / "ahle-lean-434-port.patch"
        self.port.write_text("recorded compatibility changes")
        self.enterContext(patch.object(source_lock, "AHLE_PORT_SHA256", sha256(self.port.read_bytes())))

    def test_both_source_trees_and_license_files_are_bound(self):
        source_lock.validate_ac04_source_lock(self.project)
        license_file = self.project / "LICENSE-AHLE"
        license_file.unlink()
        license_file.symlink_to(self.project / "LICENSE")
        with self.assertRaisesRegex(ValueError, "license is absent or changed: LICENSE-AHLE"):
            source_lock.validate_ac04_source_lock(self.project)
        (self.project / "OAI/Extra.lean").write_text("unreviewed source")
        with self.assertRaisesRegex(ValueError, "unexpected or changed: OAI/Extra.lean"):
            source_lock.validate_ac04_source_lock(self.project)

    def test_requires_exact_revisions(self):
        self.lock["ahle"]["revision"] = "0" * 40
        self.lockfile.write_text(json.dumps(self.lock))
        with self.assertRaisesRegex(ValueError, "pinned ahle revision"):
            source_lock.validate_ac04_source_lock(self.project)

    def test_requires_the_recorded_compatibility_patch(self):
        self.port.write_text("unreviewed patch")
        with self.assertRaisesRegex(ValueError, "compatibility patch is absent or changed"):
            source_lock.validate_ac04_source_lock(self.project)

    def test_requires_both_full_rank_limit_statements(self):
        dependencies = (
            ("mathlib", "https://github.com/leanprover-community/mathlib4.git", harness.MF23_MATHLIB_REV),
            ("leancert", "https://github.com/alerad/leancert.git", harness.MF23_LEANCERT_REV),
        )
        packages = []
        lakefile = 'name = "Fixture"\n'
        for name, url, revision in dependencies:
            lakefile += f'\n[[require]]\nname = "{name}"\ngit = "{url}"\nrev = "{revision}"\n'
            packages.append({"name": name, "url": url, "type": "git", "rev": revision, "inputRev": revision})
        (self.project / "lakefile.toml").write_text(lakefile)
        (self.project / "lake-manifest.json").write_text(json.dumps({"packagesDir": ".lake/packages", "packages": packages}))
        names = ["AlgebraicComplexity.Examples.canonicalSmallCW_limit_gt_three",
                 "AlgebraicComplexity.Examples.canonicalSmallCW_no_limit_three"]
        config = {"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": names,
                  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
        configfile = self.project / "comparator.json"
        configfile.write_text(json.dumps(config))
        self.assertEqual(harness.validate_project(self.project, "ac04"), config)
        self.assertEqual(harness.profile_toolchain("ac04", harness.load_lock()), harness.MF23_TOOLCHAIN)
        for name in names:
            with self.subTest(sole_theorem=name):
                config["theorem_names"] = [name]
                configfile.write_text(json.dumps(config))
                with self.assertRaisesRegex(harness.HarnessError, "strict rank limit and its refutation"):
                    harness.validate_project(self.project, "ac04")

"""Keep AC-05's dedicated profile on the sealed upstream sources and tools."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import ac05_source_lock as source_lock
import harness


class AC05ProfileTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.project = Path(self.temporary.name).resolve()
        self.source = self.project / "OAI/Example.lean"
        self.source.parent.mkdir()
        self.source.write_bytes(b"immutable upstream module")
        self.license = self.project / "LICENSE"
        self.license.write_bytes(b"test license")
        self.sources = {"OAI/Example.lean": source_lock.sha256(self.source.read_bytes())}
        self.lock = {"repository": source_lock.PINNED_REPOSITORY,
                     "revision": source_lock.PINNED_REVISION, "sources": self.sources}
        self.lockfile = self.project / "ac05-source-lock.json"
        self.lockfile.write_text(json.dumps(self.lock))
        normalized = json.dumps(self.sources, sort_keys=True, separators=(",", ":")).encode()
        self.enterContext(patch.object(source_lock, "PINNED_SOURCES_SHA256", source_lock.sha256(normalized)))
        self.enterContext(patch.object(source_lock, "PINNED_LICENSE_SHA256", source_lock.sha256(self.license.read_bytes())))

    def test_exact_source_set_and_license(self):
        source_lock.validate_ac05_source_lock(self.project)
        self.source.write_bytes(b"unreviewed replacement")
        with self.assertRaisesRegex(ValueError, "unexpected or changed"):
            source_lock.validate_ac05_source_lock(self.project)
        self.sources["OAI/Example.lean"] = source_lock.sha256(self.source.read_bytes())
        self.lockfile.write_text(json.dumps(self.lock))
        with self.assertRaisesRegex(ValueError, "pinned upstream closure"):
            source_lock.validate_ac05_source_lock(self.project)

    def test_no_missing_extra_or_symlinked_sources(self):
        self.source.rename(self.project / "Moved.lean")
        with self.assertRaisesRegex(ValueError, "missing files"):
            source_lock.validate_ac05_source_lock(self.project)
        self.source.symlink_to(self.project / "Moved.lean")
        with self.assertRaisesRegex(ValueError, "not an ordinary entry"):
            source_lock.validate_ac05_source_lock(self.project)
        self.source.unlink()
        (self.project / "Moved.lean").rename(self.source)
        (self.source.parent / "Extra.lean").write_bytes(b"extra")
        with self.assertRaisesRegex(ValueError, "unexpected or changed"):
            source_lock.validate_ac05_source_lock(self.project)

    def test_wrong_revision_and_changed_license(self):
        self.license.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "license is absent or changed"):
            source_lock.validate_ac05_source_lock(self.project)
        self.lock["revision"] = "0" * 40
        self.lockfile.write_text(json.dumps(self.lock))
        with self.assertRaisesRegex(ValueError, "pinned upstream revision"):
            source_lock.validate_ac05_source_lock(self.project)

    def test_uses_mf23_checker_adaptation_with_its_own_source_gate(self):
        lock = harness.load_lock()
        self.assertEqual(harness.profile_toolchain("ac05", lock), harness.profile_toolchain("mf23", lock))
        for entry in lock["files"]:
            self.assertEqual(harness.expected_source_sha256(entry, "ac05"),
                             harness.expected_source_sha256(entry, "mf23"))
        (self.project / "lakefile.toml").write_text('name = "Fixture"\n')
        self.lockfile.unlink()
        with self.assertRaisesRegex(harness.HarnessError, "AC-05 source lock is absent"):
            harness.validate_project(self.project, "ac05")

    def test_verifier_rejects_profile_path_mismatch(self):
        tool_dir = self.project / "tools"
        environment = {"TMPDIR": str(self.project)}
        with (patch.object(harness, "linux_requirements"),
              patch.object(harness, "validated_tools", return_value=({}, environment)),
              patch.object(harness, "run_controls"),
              patch.object(harness, "new_logdir", return_value=tool_dir / "logs"),
              patch.object(harness, "snapshot") as snapshot):
            for path, profile in ((harness.AC05_PROJECT, "default"), ("other/lean", "ac05")):
                with self.subTest(path=path, profile=profile):
                    snapshot.return_value = ({"project": path}, {})
                    with self.assertRaisesRegex(harness.HarnessError, "canonical AC-05 project"):
                        harness.verify(self.project, tool_dir, profile)

    def test_requires_mathlib_and_leancert_pins_and_full_refutation(self):
        dependencies = {
            "mathlib": ("https://github.com/leanprover-community/mathlib4.git", harness.MF23_MATHLIB_REV),
            "leancert": ("https://github.com/alerad/leancert.git", harness.MF23_LEANCERT_REV),
        }
        lakefile = 'name = "Fixture"\n'
        packages = []
        for name, (url, revision) in dependencies.items():
            lakefile += f'\n[[require]]\nname = "{name}"\ngit = "{url}"\nrev = "{revision}"\n'
            packages.append({"name": name, "url": url, "type": "git", "rev": revision, "inputRev": revision})
        (self.project / "lakefile.toml").write_text(lakefile)
        manifest = self.project / "lake-manifest.json"
        manifest.write_text(json.dumps({"packagesDir": ".lake/packages", "packages": packages}))
        config = {"challenge_module": "Challenge", "solution_module": "Solution",
                  "theorem_names": ["NLA.AC05.not_originalConjecture"],
                  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
        configfile = self.project / "comparator.json"
        configfile.write_text(json.dumps(config))
        self.assertEqual(harness.validate_project(self.project, "ac05"), config)
        config["theorem_names"] = ["NLA.AC05.witness_rank_limit"]
        configfile.write_text(json.dumps(config))
        with self.assertRaisesRegex(harness.HarnessError, "original conjecture refutation"):
            harness.validate_project(self.project, "ac05")
        packages.pop()
        manifest.write_text(json.dumps({"packagesDir": ".lake/packages", "packages": packages}))
        with self.assertRaisesRegex(harness.HarnessError, "AC-05 requires the reviewed LeanCert"):
            harness.validate_project(self.project, "ac05")
        packages[0]["inputRev"] = "main"
        manifest.write_text(json.dumps({"packagesDir": ".lake/packages", "packages": packages}))
        with self.assertRaisesRegex(harness.HarnessError, "AC-05 Mathlib manifest"):
            harness.validate_project(self.project, "ac05")

"""Temporary receipt/layout fixtures only; these never execute a compiler."""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("package_msvc", Path(__file__).parents[1] / "package-windows-msvc-producer.py")
owner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(owner)


class PackageGuards(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.stage = self.root / "canonical"
        self.stage.mkdir()
        (self.stage / "simple.exe").write_bytes(b"explicit non-executable layout fixture")
        self.binary_sha = owner.sha(self.stage / "simple.exe")
        self.sanity = {"schema": "simple-bootstrap-sanity-evidence-v1", "status": "pass",
                       "candidate_sha256_before": self.binary_sha, "candidate_sha256_after": self.binary_sha}
        self.provenance = {"status": "pass", "platform": "x86_64-pc-windows-msvc",
                           "artifact_kind": "pure-simple-bootstrap-compiler", "stage3_sanity_status": "pass",
                           "stage3_sha256": self.binary_sha}
        self.write_receipts()

    def write_receipts(self):
        def write(path, values):
            path.write_text("".join(f"{key}={value}\n" for key, value in values.items()), encoding="utf-8")
        write(self.stage / "stage3-sanity.env", self.sanity)
        self.provenance["stage3_sanity_evidence_sha256"] = owner.sha(self.stage / "stage3-sanity.env")
        write(self.stage / "provenance.env", self.provenance)

    def test_matching_receipts_and_layout(self):
        runtime = self.stage / "stage2-runtime-authority"
        runtime.mkdir()
        (runtime / "owned.dll").write_bytes(b"fixture runtime bytes")
        cache = self.stage / "stage3-native-cache"
        cache.mkdir()
        (cache / "unowned.o").write_bytes(b"fixture cache")
        _, digest = owner.validate_admission(self.stage)
        copied = owner.copy_product(self.stage, self.root / "package", digest)
        self.assertEqual(owner.sha(copied), self.binary_sha)
        self.assertEqual((copied.parent / "owned.dll").read_bytes(), b"fixture runtime bytes")
        self.assertFalse((copied.parent / "stage3-native-cache").exists())

    def test_wrong_canonical_status(self):
        self.provenance["status"] = "fail"
        self.write_receipts()
        with self.assertRaisesRegex(ValueError, "canonical admission status"):
            owner.validate_admission(self.stage)

    def test_changed_admitted_binary(self):
        (self.stage / "simple.exe").write_bytes(b"different fixture")
        with self.assertRaisesRegex(ValueError, "admitted binary SHA"):
            owner.validate_admission(self.stage)

    def test_changed_sanity_file(self):
        (self.stage / "stage3-sanity.env").write_text("status=pass\n")
        with self.assertRaisesRegex(ValueError, "canonical sanity SHA"):
            owner.validate_admission(self.stage)

    def test_sanity_changed_candidate(self):
        self.sanity["candidate_sha256_after"] = "0" * 64
        self.write_receipts()
        with self.assertRaisesRegex(ValueError, "candidate_sha256_after"):
            owner.validate_admission(self.stage)

    def test_wrong_sanity_schema(self):
        self.sanity["schema"] = "unrecognized"
        self.write_receipts()
        with self.assertRaisesRegex(ValueError, "canonical sanity schema"):
            owner.validate_admission(self.stage)

    def test_ambiguous_runtime_dll(self):
        for name, payload in (("one", b"first"), ("two", b"second")):
            directory = self.stage / name
            directory.mkdir()
            (directory / "collision.dll").write_bytes(payload)
        with self.assertRaisesRegex(ValueError, "runtime DLL collision"):
            owner.copy_product(self.stage, self.root / "package", self.binary_sha)


class CanonicalStorageBoundary(unittest.TestCase):
    """New storage/receipt boundary only; no compiler or old guard replay."""
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="msvc-storage-boundary-")
        self.root = Path(self.temp.name).resolve()
        self.assertEqual(self.root.parent, Path(tempfile.gettempdir()).resolve())
        self.assertTrue(self.root.name.startswith("msvc-storage-boundary-"))
        self.addCleanup(self.temp.cleanup)
        self.source = self.root / "pinned-source"
        self.source.mkdir()
        self.revision = "a" * 40
        (self.source / ".bootstrap-pinned-sha").write_text(self.revision + "\n")
        self.storage = self.source / ".simple/storage"
        self.output = self.storage / "build/bootstrap"
        self.output.mkdir(parents=True)
        self.receipt = self.root / "canonical-storage.sdn"
        self.row = {"schema": "simple-bootstrap-storage-v1", "worktree_root": str(self.storage),
                    "output_root": str(self.output), "output_source": "centralized-default", "legacy_override": "false"}
        self.write_receipt()

    def write_receipt(self):
        self.receipt.write_text("".join(f"{key}={value}\n" for key, value in self.row.items()))

    def test_pinned_storage_differs_from_controller_legacy_path(self):
        resolved = owner.storage_context(self.source, self.receipt, self.output, self.revision)
        self.assertEqual(resolved, self.output)
        self.assertNotEqual(resolved, self.root / "build/bootstrap")

    def test_other_output_cannot_masquerade_as_projection(self):
        other = self.root / "wrong-output"
        other.mkdir()
        with self.assertRaisesRegex(ValueError, "projected output root"):
            owner.storage_context(self.source, self.receipt, other, self.revision)

    def test_source_pin_must_match(self):
        with self.assertRaisesRegex(ValueError, "canonical source pin"):
            owner.storage_context(self.source, self.receipt, self.output, "b" * 40)

    def test_stage3_candidate_comes_from_canonical_receipt(self):
        stage = self.output / "stage3/x86_64-pc-windows-msvc"
        stage.mkdir(parents=True)
        candidate = stage / "simple.exe"
        candidate.write_bytes(b"non-executable receipt fixture")
        (stage / "provenance.env").write_text("stage3_path=" + str(candidate) + "\n")
        self.assertEqual(owner.stage3_location(self.output), stage)
        other = self.root / "wrong.exe"
        other.write_bytes(b"unadmitted fixture")
        (stage / "provenance.env").write_text("stage3_path=" + str(other) + "\n")
        with self.assertRaisesRegex(ValueError, "canonical stage3 executable path"):
            owner.stage3_location(self.output)


if __name__ == "__main__":
    unittest.main()

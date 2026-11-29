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


if __name__ == "__main__":
    unittest.main()

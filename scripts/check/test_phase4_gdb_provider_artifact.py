"""Actions metadata contract doubles only; no dependency or native qualification."""
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import types
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("provider_artifact", Path(__file__).with_name("phase4-gdb-provider-artifact.py"))
owner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(owner)


class ProviderArtifactPins(unittest.TestCase):
    def fixture(self):
        source = "a" * 40
        environment = {"GDB_PIN_RUN": "123", "GDB_PIN_ARTIFACT": "456", "GDB_PIN_SOURCE": source,
                       "GDB_PIN_NAME": "private-gdb", "GDB_PIN_MANIFEST_SHA256": "b" * 64,
                       "GDB_PIN_TREE_SHA256": "c" * 64, "GITHUB_SHA": "d" * 40,
                       "GITHUB_REPOSITORY": "fixture/repository"}
        artifact = {"id": 456, "expired": False, "name": "private-gdb", "workflow_run": {"id": 123, "head_sha": source}}
        run = {"head_sha": source, "status": "completed", "conclusion": "success", "path": ".github/workflows/t32-tools-build.yml"}
        return environment, artifact, run

    def invoke(self, mode, environment, responses=None, reader=None):
        def api(*args, **kwargs):
            return types.SimpleNamespace(returncode=0, stdout=json.dumps(responses.pop(0)).encode())
        loader = types.SimpleNamespace(exec_module=lambda module: None)
        with patch.dict(os.environ, environment, clear=True), patch("sys.argv", ["artifact", mode]), \
             patch.object(owner.subprocess, "run", side_effect=api), \
             patch.object(owner.importlib.util, "spec_from_file_location", return_value=types.SimpleNamespace(loader=loader)), \
             patch.object(owner.importlib.util, "module_from_spec", return_value=reader):
            owner.main()

    def test_exact_successful_metadata_then_full_tree_lineage(self):
        environment, artifact, run = self.fixture()
        with tempfile.TemporaryDirectory() as temporary:
            previous = Path.cwd()
            try:
                os.chdir(temporary)
                self.invoke("metadata", environment, [artifact, run])
                calls = []
                def read_provider(manifest, manifest_sha, tree_sha):
                    calls.append((manifest, manifest_sha, tree_sha))
                    return {"source": environment["GDB_PIN_SOURCE"], "run": "123"}
                self.invoke("verify", environment, reader=types.SimpleNamespace(read_provider=read_provider))
                self.assertEqual(calls[0][1:], ("b" * 64, "c" * 64))
                self.assertIn("full_tree_verified: true", Path("build/phase4-tools/evidence/gdb-provider-artifact.sdn").read_text())
            finally:
                os.chdir(previous)

    def test_failed_run_cannot_write_admission_metadata(self):
        environment, artifact, run = self.fixture()
        run["conclusion"] = "failure"
        self.refused_metadata(environment, artifact, run, "not successful")

    def test_artifact_from_different_source_refused(self):
        environment, artifact, run = self.fixture()
        artifact["workflow_run"]["head_sha"] = "e" * 40
        self.refused_metadata(environment, artifact, run, "lineage mismatch")

    def test_wrong_workflow_cannot_supply_provider(self):
        environment, artifact, run = self.fixture()
        run["path"] = ".github/workflows/unrelated.yml"
        self.refused_metadata(environment, artifact, run, "workflow mismatch")

    def refused_metadata(self, environment, artifact, run, diagnostic):
        with tempfile.TemporaryDirectory() as temporary:
            previous = Path.cwd()
            try:
                os.chdir(temporary)
                with self.assertRaisesRegex(SystemExit, diagnostic):
                    self.invoke("metadata", environment, [artifact, run])
                self.assertFalse(Path("build/phase4-tools/evidence/gdb-provider-artifact.sdn").exists())
            finally:
                os.chdir(previous)

    def test_changed_pins_refused_before_payload_verifier(self):
        environment, artifact, run = self.fixture()
        with tempfile.TemporaryDirectory() as temporary:
            previous = Path.cwd()
            try:
                os.chdir(temporary)
                self.invoke("metadata", environment, [artifact, run])
                environment["GDB_PIN_TREE_SHA256"] = "e" * 64
                with self.assertRaisesRegex(SystemExit, "pins changed"):
                    self.invoke("verify", environment)
            finally:
                os.chdir(previous)

    def test_manifest_source_not_just_payload_hash_must_match(self):
        environment, artifact, run = self.fixture()
        with tempfile.TemporaryDirectory() as temporary:
            previous = Path.cwd()
            try:
                os.chdir(temporary)
                self.invoke("metadata", environment, [artifact, run])
                reader = types.SimpleNamespace(read_provider=lambda *args: {"source": "e" * 40, "run": "123"})
                with self.assertRaisesRegex(SystemExit, "manifest lineage mismatch"):
                    self.invoke("verify", environment, reader=reader)
                self.assertNotIn("full_tree_verified", Path("build/phase4-tools/evidence/gdb-provider-artifact.sdn").read_text())
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()

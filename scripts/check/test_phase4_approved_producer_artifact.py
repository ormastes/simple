"""Mocked Actions metadata and real temporary byte-copy pin checks; not admission."""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("approved_producer", Path(__file__).with_name("phase4-approved-producer-artifact.py"))
owner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(owner)


class ApprovedProducerArtifactTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.content = b"actual temporary fixture bytes, not an executable"
        self.env = {
            "PIN_RUN": "100", "PIN_ARTIFACT": "200", "PIN_SOURCE": "a"*40,
            "PIN_SHA256": hashlib.sha256(self.content).hexdigest(), "PIN_PHASE": "3",
            "PIN_PLATFORM": "windows-x86_64", "PIN_WORKFLOW": ".github/workflows/phase-ladder.yml",
            "PIN_ARTIFACT_NAME": "ladder-windows-x86_64-r1", "PIN_ROOT": str(self.root),
            "GITHUB_REPOSITORY": "fixture/repo", "GITHUB_SHA": "b"*40,
        }
        self.artifact = {"id": 200, "expired": False, "name": self.env["PIN_ARTIFACT_NAME"],
                         "workflow_run": {"id": 100, "head_sha": "a"*40}}
        self.run = {"head_sha": "a"*40, "status": "completed", "conclusion": "success",
                    "path": self.env["PIN_WORKFLOW"]}

    def invoke(self, mode, artifact=None, run=None, changes=None):
        env = dict(self.env, **(changes or {}))
        def fake_gh(argv, **kwargs):
            value = (artifact if artifact is not None else self.artifact) if "/artifacts/" in argv[-1] else (run if run is not None else self.run)
            return SimpleNamespace(returncode=0, stdout=json.dumps(value))
        with patch.dict(os.environ, env, clear=True), patch.object(owner.sys, "argv", ["owner", mode]), patch.object(owner.subprocess, "run", side_effect=fake_gh):
            owner.main()

    def handoff(self, content=None, phase="3"):
        path = self.root / "pinned-producer/windows-x86_64-p3"
        path.mkdir(parents=True)
        (path/"PHASE").write_text(phase)
        (path/"simple.exe").write_bytes(self.content if content is None else content)

    def test_valid_metadata_and_actual_copy(self):
        self.invoke("metadata")
        self.handoff()
        self.invoke("restore")
        self.assertEqual((self.root/"lane/stage3/simple.exe").read_bytes(), self.content)
        self.assertIn("bytes_verified: true", (self.root/"evidence/approved-producer-artifact.sdn").read_text())

    def test_reject_metadata_mismatches(self):
        for label, artifact_change, run_change in [
            ("run", {"workflow_run": {"id": 101, "head_sha": "a"*40}}, {}),
            ("source", {"workflow_run": {"id": 100, "head_sha": "c"*40}}, {}),
            ("workflow", {}, {"path": ".github/workflows/unapproved.yml"}),
            ("name", {"name": "different"}, {}),
            ("expiry", {"expired": True}, {}),
            ("status", {}, {"status": "in_progress"}),
            ("conclusion", {}, {"conclusion": "failure"}),
            ("run-source", {}, {"head_sha": "c"*40}),
            ("artifact-id", {"id": 201}, {}),
        ]:
            with self.subTest(label=label):
                artifact = dict(copy.deepcopy(self.artifact), **artifact_change)
                run = dict(self.run, **run_change)
                with self.assertRaises(SystemExit):
                    self.invoke("metadata", artifact, run)
                self.assertFalse((self.root/"lane/stage3").exists())

    def test_reject_phase_below_gate(self):
        with self.assertRaises(SystemExit): self.invoke("metadata", changes={"PIN_PHASE": "2"})

    def test_reject_wrong_handoff_phase(self):
        self.invoke("metadata"); self.handoff(phase="4")
        with self.assertRaises(SystemExit): self.invoke("restore")
        self.assertFalse((self.root/"lane/stage3").exists())

    def test_reject_hash_mismatch(self):
        self.invoke("metadata"); self.handoff(content=b"other bytes")
        with self.assertRaises(SystemExit): self.invoke("restore")
        self.assertFalse((self.root/"lane/stage3").exists())

    def test_reject_missing_metadata_receipt(self):
        self.handoff()
        with self.assertRaises(SystemExit): self.invoke("restore")
        self.assertFalse((self.root/"lane/stage3").exists())

    def test_reject_changed_pins_after_metadata(self):
        self.invoke("metadata"); self.handoff()
        with self.assertRaises(SystemExit): self.invoke("restore", changes={"PIN_SOURCE": "c"*40})
        self.assertFalse((self.root/"lane/stage3").exists())

    def test_nonladder_workflow_explicit_identity(self):
        self.env.update(PIN_PLATFORM="windows-x86_64-msvc", PIN_WORKFLOW=".github/workflows/windows-build.yml", PIN_ARTIFACT_NAME="approved-producer-windows-x86_64-msvc-p3-"+"a"*40)
        self.artifact["name"] = self.env["PIN_ARTIFACT_NAME"]
        self.run["path"] = self.env["PIN_WORKFLOW"]
        self.invoke("metadata")
        path = self.root/"pinned-producer/windows-x86_64-msvc-p3"
        path.mkdir(parents=True)
        (path/"PHASE").write_text("3")
        (path/"simple.exe").write_bytes(self.content)
        self.invoke("restore")
        self.assertEqual((self.root/"lane/stage3/simple.exe").read_bytes(), self.content)


if __name__ == "__main__":
    unittest.main()

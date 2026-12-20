"""Controls for the official Actions producer archive intake."""
import importlib.util
import stat
import tempfile
import unittest
from pathlib import Path
from zipfile import ZipFile, ZipInfo

SPEC = importlib.util.spec_from_file_location(
    "actions_handoff", Path(__file__).resolve().parents[1] / "fetch-whole-test-actions-handoff.py"
)
handoff = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(handoff)
REPO = "ormastes/simple"
PREFIX = f"repos/{REPO}"
SHA = "a" * 40
RUN = f"{PREFIX}/actions/runs/200"
ATTEMPT = f"{RUN}/attempts/1"
JOBS = f"{ATTEMPT}/jobs?per_page=100"
ARTIFACTS = f"{RUN}/artifacts?per_page=100"
ARTIFACT = f"{PREFIX}/actions/artifacts/300"
PACKAGE = "simple-bootstrap-0.0.0-actions.200.1-linux-x86_64.spk"


class IdentityTest(unittest.TestCase):
    def setUp(self):
        repo = {"id": 10, "full_name": REPO}
        self.run_data = {
            "id": 200, "run_attempt": 1, "run_number": 99, "workflow_id": 20,
            "path": handoff.WORKFLOW_PATH, "repository": repo, "head_repository": repo,
            "event": "workflow_dispatch", "head_sha": SHA, "status": "completed",
            "conclusion": "failure",
        }
        self.job = {
            "name": handoff.JOB_NAME, "run_id": 200, "run_attempt": 1, "head_sha": SHA,
            "status": "completed", "conclusion": "success",
        }
        self.artifact = {
            "id": 300, "name": "phase-ladder-handoff-linux-x86_64-200-99-attempt-1",
            "expired": False, "digest": "sha256:" + "b" * 64,
            "workflow_run": {
                "id": 200, "repository_id": 10, "head_repository_id": 10, "head_sha": SHA,
            },
        }
        self.comparison = {"status": "ahead"}
        self.responses = {
            PREFIX: repo,
            f"{PREFIX}/actions/workflows/phase-ladder.yml": {
                "id": 20, "path": handoff.WORKFLOW_PATH,
            },
            ATTEMPT: self.run_data,
            f"{PREFIX}/branches/main": {"protected": True, "commit": {"sha": "b" * 40}},
            f'{PREFIX}/compare/{SHA}...{"b" * 40}': self.comparison,
            f"{PREFIX}/branches/release%2F1.0.0": {"protected": False},
            JOBS: [{"jobs": []}, {"jobs": [self.job]}],
            ARTIFACTS: [{"artifacts": []}, {"artifacts": [self.artifact]}],
            ARTIFACT: self.artifact,
        }

    def api(self, endpoint, *, paginated=False):
        self.assertEqual(paginated, endpoint in (JOBS, ARTIFACTS))
        return self.responses[endpoint]

    def discover(self):
        return handoff.discover(self.api, REPO, 200, 1, SHA)

    def test_successful_handoff_in_partially_failed_ladder(self):
        self.assertEqual(self.discover(), (ARTIFACT, "b" * 64, 99))

    def test_retry_is_refused_before_looking_up_artifacts(self):
        with self.assertRaisesRegex(handoff.Refused, "first ladder attempt"):
            handoff.discover(self.api, REPO, 200, 2, SHA)

    def test_scheduler_authority(self):
        for key, invalid in [
            ("path", ".github/workflows/other.yml"), ("event", "pull_request"),
            ("workflow_id", 21), ("head_repository", {"id": 999}),
            ("head_sha", "c" * 40), ("run_attempt", 2), ("status", "in_progress"),
        ]:
            with self.subTest(key=key):
                original = self.run_data[key]
                self.run_data[key] = invalid
                with self.assertRaises(handoff.Refused):
                    self.discover()
                self.run_data[key] = original
        self.comparison["status"] = "diverged"
        with self.assertRaisesRegex(handoff.Refused, "outside the protected branches"):
            self.discover()

    def test_unfinished_or_wrong_attempt_job(self):
        for key, invalid in [("conclusion", "failure"), ("run_attempt", 2)]:
            original = self.job[key]
            self.job[key] = invalid
            with self.assertRaisesRegex(handoff.Refused, "job did not succeed"):
                self.discover()
            self.job[key] = original

    def test_artifact_refusals(self):
        for key, invalid in [
            ("expired", True), ("digest", "b" * 64), ("workflow_run", {"id": 999}),
        ]:
            with self.subTest(key=key):
                original = self.artifact[key]
                self.artifact[key] = invalid
                with self.assertRaises(handoff.Refused):
                    self.discover()
                self.artifact[key] = original
        self.responses[ARTIFACTS][1]["artifacts"].append(self.artifact)
        with self.assertRaisesRegex(handoff.Refused, "duplicate"):
            self.discover()


class ArchiveTest(unittest.TestCase):
    def check_archive(self, *, bad_hash=False, extra=None, kind=0, succeeds=False):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            archive = directory / "handoff.zip"
            output = directory / "output"
            output.mkdir()
            with ZipFile(archive, "w") as zipped:
                zipped.writestr(handoff.MANIFEST, "manifest")
                payload = ZipInfo(PACKAGE)
                payload.create_system = 3
                payload.external_attr = (kind | 0o600) << 16
                zipped.writestr(payload, "package")
                zipped.writestr(f"{PACKAGE}.sha256", "checksum")
                if extra is not None:
                    zipped.writestr(extra, "extraneous")
            expected = "0" * 64 if bad_hash else handoff.sha256(archive)
            if succeeds:
                handoff.unpack(archive, expected, PACKAGE, output)
                self.assertEqual((output / PACKAGE).read_text(), "package")
            else:
                with self.assertRaises(handoff.Refused):
                    handoff.unpack(archive, expected, PACKAGE, output)
                self.assertEqual(list(output.iterdir()), [])

    def test_exact_archive(self):
        self.check_archive(succeeds=True)

    def test_modified_archive(self):
        self.check_archive(bad_hash=True)

    def test_traversal_and_symbolic_link(self):
        self.check_archive(extra="../escaped")
        self.check_archive(kind=stat.S_IFLNK)


if __name__ == "__main__":
    unittest.main()

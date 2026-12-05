"""Exercise the Linux workflow step and its real provisioner with a failing bootstrap."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import unittest


REPO = Path(__file__).resolve().parents[3]
WORKFLOW = (REPO / ".github/workflows/linux-selfhosted-runtime-smoke.yml").read_text()
STEP = WORKFLOW.split("    - name: Provision self-hosted bin/simple\n")[1].split("\n    - name:")[0]
SHELL = textwrap.dedent(STEP.split("      run: |\n")[1])
PROVISION = "scripts/ci/provision-cache-writer-runtime.shs"
REPORT = "scripts/ci/report-linux-smoke-stage2.py"


class Stage2Smoke(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        subprocess.run(["git", "init", "-q", self.root], check=True)
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "-c", "core.hooksPath=/dev/null", "commit", "-q", "--allow-empty", "-m", "fixture")
        self.env = dict(os.environ, HOME=str(self.root / "home"),
                        SIMPLE_USER_STORAGE_ROOT=str(self.root / "user-storage"),
                        GITHUB_RUN_ID="123", GITHUB_RUN_ATTEMPT="2", GITHUB_SHA=self.git("rev-parse", "HEAD"))
        for key in ("SIMPLE_CI_TYPED_BOOTSTRAP_ERRORS", "SIMPLE_WORKTREE_STORAGE_ROOT"):
            self.env.pop(key, None)
        for name in (REPORT, PROVISION, "scripts/lib/storage-roots.shs"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPO / name, self.root / name)
        bootstrap = self.root / "scripts/bootstrap/bootstrap-from-scratch.sh"
        bootstrap.parent.mkdir()
        bootstrap.write_text("""set -eu
base=$SIMPLE_WORKTREE_STORAGE_ROOT/build/bootstrap
mkdir -p "$base"
echo raw-private-value >"$base/rust-authority-fingerprint-error.log"
echo 'bounded bootstrap diagnostic' >&2
if [ -d fixture ]; then
  matrix="$base/stage2-compiler-tests/x86_64-unknown-linux-gnu"
  mkdir -p "$matrix"
  cp -R fixture/. "$matrix/"
fi
exit "${FIXTURE_EXIT:-1}"
""")
        self.matrix = self.root / ".simple/storage/build/bootstrap/stage2-compiler-tests/x86_64-unknown-linux-gnu"
        self.fixture = self.root / "fixture"
        (self.fixture / "verification").mkdir(parents=True)
        self.summary = self.fixture / "verification/summary.env"
        self.rejection = self.fixture / "rejection.env"
        sha = "a" * 64
        self.rejection.write_text(f"""schema=simple-bootstrap-stage2-compiler-tests-v1
status=rejected
reason=stage2-compiler-tests-failed
strategy=normal
candidate_sha256={sha}
verification_status=124
verification_summary={self.matrix}/verification/summary.env
""")
        self.summary.write_text(f"""schema=bootstrap-phase-verification-v1
phase=stage2
verification_backend=llvm
strategy=normal
hash_policy=canonical
expected_compiler_sha256={sha}
actual_compiler_sha256={sha}
task=compiler_cli_build|result=TIMEOUT|status=124|log=/raw-private-value|executed=8|passed=7|failed=1|skipped=0
task=test_runner_build|result=BLOCKED|status=raw-private-value
task=raw-private-value|result=FAIL|status=1
overall=FAIL
terminal_failures=3
""")

    def git(self, *args):
        return subprocess.check_output(["git", "-C", self.root, *args], text=True).strip()

    def step(self, **env):
        self.assertIn("SIMPLE_CI_TYPED_BOOTSTRAP_ERRORS: '1'", STEP)
        result = subprocess.run(["sh", "-ec", SHELL], cwd=self.root, text=True, capture_output=True,
                                env=dict(self.env, SIMPLE_CI_TYPED_BOOTSTRAP_ERRORS="1", **env))
        self.assertEqual(result.returncode, int(env.get("FIXTURE_EXIT", "1")), result.stderr)
        self.assertEqual(result.stderr, "bounded bootstrap diagnostic\n")
        self.assertNotIn("raw-private-value", result.stdout)
        return result.stdout

    def test_exact_public_report_and_status(self):
        self.assertEqual(self.step(),
            f"stage2-matrix run=123 attempt=2 commit={self.env['GITHUB_SHA']} status=124 overall=FAIL terminal_failures=3 omitted_rows=1\n"
            "stage2-task task=compiler_cli_build result=TIMEOUT status=124 executed=8 passed=7 failed=1 skipped=0\n"
            "stage2-task task=test_runner_build result=BLOCKED status=unknown\n")

    def test_existing_evidence_is_not_reported(self):
        self.matrix.parent.mkdir(parents=True)
        self.fixture.rename(self.matrix)
        self.assertEqual(self.step(), "")

    def test_rejects_unbound_evidence(self):
        original = self.summary.read_text()
        for old, new in (("actual_compiler_sha256=a", "actual_compiler_sha256=b"),
                         ("phase=stage2", "phase=stage3"), ("phase=stage2", "phase=stage2\nphase=stage2")):
            with self.subTest(new=new):
                self.summary.write_text(original.replace(old, new))
                self.assertEqual(self.step(), "stage2-matrix report=unavailable\n")
                shutil.rmtree(self.matrix)
        self.summary.write_text(original)
        self.assertEqual(self.step(GITHUB_SHA="0" * 40), "stage2-matrix report=unavailable\n")

    def test_rejects_indirect_or_oversize_evidence(self):
        target = self.root / "private"
        self.summary.rename(target)
        self.summary.symlink_to(target)
        self.assertEqual(self.step(), "stage2-matrix report=unavailable\n")
        shutil.rmtree(self.matrix)
        self.summary.unlink()
        self.summary.write_bytes(b"x" * (1024 * 1024 + 1))
        self.assertEqual(self.step(), "stage2-matrix report=unavailable\n")

    def test_row_limit_prioritizes_failures(self):
        self.summary.write_text("task=module_compile_object|result=PASS|status=0\n" * 40 + self.summary.read_text())
        output = self.step().splitlines()
        self.assertEqual(len(output), 21)
        self.assertIn("omitted_rows=23", output[0])
        self.assertIn("result=TIMEOUT", output[1])

    def test_earlier_failure_and_legacy_default(self):
        shutil.rmtree(self.fixture)
        self.assertEqual(self.step(FIXTURE_EXIT="73"), "")
        result = subprocess.run(["sh", PROVISION], cwd=self.root, text=True, capture_output=True,
                                env=dict(self.env, FIXTURE_EXIT="73"))
        self.assertEqual(result.returncode, 73)
        self.assertEqual(result.stderr, "bounded bootstrap diagnostic\nraw-private-value\n")


if __name__ == "__main__":
    unittest.main()

"""Exercise the Linux workflow step and its real provisioner with a failing bootstrap."""

import hashlib
import importlib.util
import io
from contextlib import redirect_stdout
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import unittest
from unittest.mock import patch


REPO = Path(__file__).resolve().parents[3]
WORKFLOW = (REPO / ".github/workflows/linux-selfhosted-runtime-smoke.yml").read_text()
STEP = WORKFLOW.split("    - name: Provision self-hosted bin/simple\n")[1].split("\n    - name:")[0]
SHELL = textwrap.dedent(STEP.split("      run: |\n")[1])
PROVISION = "scripts/ci/provision-cache-writer-runtime.shs"
REPORT = "scripts/ci/report-linux-smoke-stage2.py"


@unittest.skipIf(os.name != "posix", "exercises the POSIX/linux self-hosted runtime workflow (sh, sha256sum, symlinks)")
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

    def make_cli_log(self):
        log = self.fixture / "verification/logs/compiler_cli_build.log"
        log.parent.mkdir()
        summary = self.summary.read_text().replace("/raw-private-value", str(self.matrix / "verification/logs" / log.name))
        self.summary.write_text("compiler_cli_entry=src/app/cli/_CliMain/main_and_help.spl\n" + summary)
        return log

    def test_cli_progress_uses_only_last_complete_known_record(self):
        log = self.make_cli_log()
        build = "[build] phase=hir state=running unit_kind=modules done=3 total=17 remaining=14 succeeded=3 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=10 dt_ms=1 current=/raw-private-value"
        log.write_text("x" * (4 * 1024 * 1024) + "\n" + build + "\n" + build.replace("phase=hir", "phase=raw-private-value") + "\n")
        self.assertIn("stage2-cli-progress entry=full phase=hir done=3 total=17 cached=0 failed=0\n", self.step())
        shutil.rmtree(self.matrix)
        log.write_text(build + "\n[mir] 8/10 rss_mib=8 elapsed_s=12 module=/raw-private-value\n" + build)
        self.assertIn("stage2-cli-progress entry=full phase=mir done=8 total=10\n", self.step())
        shutil.rmtree(self.matrix)
        outside = self.root / "outside"
        log.rename(outside)
        log.symlink_to(outside)
        self.assertIn("stage2-cli-progress entry=full phase=unobserved\n", self.step())

    def make_bound_candidate(self, backfill=False, archive_magic=True, continuation_fixture=False):
        # Exercise the real capsule publisher and resolver against a small source tree.
        for path in ("src/compiler", "src/app", "src/lib", "src/os", "src/runtime", "src/package_ownership",
                     "src/plugins", "src/compositions", "examples/10_tooling",
                     "test/03_system/app/bootstrap_builder/feature", "test/fixtures/bootstrap_builder"):
            (self.root / path).mkdir(parents=True)
        for name in ("scripts/bootstrap/phase2-runtime-binding.shs", "scripts/bootstrap/phase2-runtime-capsule.shs",
                     "scripts/check/check-stage2-publication-commit.shs", "scripts/check/lib/bootstrap-stage3-provenance.shs"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPO / name, self.root / name)
        shutil.copytree(REPO / "scripts/check/lib/bootstrap-stage3", self.root / "scripts/check/lib/bootstrap-stage3")
        (self.root / "scripts/bootstrap/stage2-build-input-app-dirs.txt").write_text("cli\n")
        if continuation_fixture:
            # The real binding publisher/resolver below runs unchanged. This
            # fixture captures the continuation controller's exact invocation;
            # it does not emulate compiler-test admission semantics.
            (self.root / "scripts/bootstrap/admit-built-stage2-compiler-tests.shs").write_text(
                'set -eu\nprintf "%s\\n" "$@" >>"$CONTINUATION_PROBE"\n'
                'printf "threads=%s workers=%s internal=%s campaign=%s\\n" '
                '"$BOOTSTRAP_VERIFY_BUILD_THREADS" "$BOOTSTRAP_VERIFY_TEST_WORKERS" '
                '"$BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT" "$BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS" '
                '>>"$CONTINUATION_PROBE"\n'
                'for a in "$@"; do case "$a" in --output=*) out=${a#*=};; esac; done\n'
                'plat=x86_64-unknown-linux-gnu\nmatrix="$out/stage2-compiler-tests/$plat"\n'
                'if [ "${CONTINUATION_TEST_LOG:-0}" = 1 ]; then\n'
                '  printf "[mir] 7/20 rss_mib=2 elapsed_s=1 module=private-new\\n" >"$matrix/verification/logs/compiler_cli_build.log"\n'
                '  printf "[hir-cache] hits=5 misses=3 stores=2 refused=1 io_failed=0 reason=private dir=/private\\n" >>"$matrix/verification/logs/compiler_cli_build.log"\n'
                'fi\n'
                '[ "${CONTINUATION_TEST_RESULT:-1}" = 0 ] || exit 1\n'
                'candidate="$out/stage3/$plat/stage2-admitted/simple"\n'
                'sha=$(sha256sum "$candidate" | cut -d " " -f1)\n'
                'source_sha=$(sed -n "s/^source_snapshot_sha256=//p" "$(dirname "$candidate")/admission.env")\n'
                'printf "schema=bootstrap-phase-verification-v1\\nphase=stage2\\nhash_policy=canonical\\n'
                'expected_compiler_sha256=%s\\nactual_compiler_sha256=%s\\noverall=PASS\\nterminal_failures=0\\n" '
                '"$sha" "$sha" >"$matrix/verification/summary.env"\n'
                'summary_sha=$(sha256sum "$matrix/verification/summary.env" | cut -d " " -f1)\n'
                'printf "schema=simple-bootstrap-stage2-compiler-tests-v1\\nstatus=pass\\n'
                'candidate=%s\\ncandidate_sha256=%s\\nsource_snapshot_sha256=%s\\nverification_summary_sha256=%s\\n" '
                '"$candidate" "$sha" "$source_sha" "$summary_sha" >"$matrix/stage2-compiler-tests.env"\n')
        (self.root / "src/compiler/example.spl").write_text("fn main():\n    0\n")
        self.git("add", "--", "src", "scripts/bootstrap", "scripts/check/lib")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "-c", "core.hooksPath=/dev/null", "commit", "-q", "-m", "fixture sources")
        self.env["GITHUB_SHA"] = self.git("rev-parse", "HEAD")
        base = self.matrix.parents[1]
        prov = base / "stage3" / self.matrix.name
        candidate = prov / "stage2-admitted/simple"
        runtime = prov / "stage2-runtime-authority"
        candidate.parent.mkdir(parents=True)
        (runtime / "deps").mkdir(parents=True)
        shutil.copy("/bin/true", candidate)
        shutil.copy("/bin/false", runtime / "simple")
        digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
        seed_sha, sha = digest(runtime / "simple"), digest(candidate)
        # Real non-thin archive container; the fixture tests copying and SHA,
        # not the archive member's execution semantics.
        def archive(label):
            payload = label.encode("ascii")
            header = f"fixture.o/      0           0     0     644     {len(payload):<10}`\n".encode("ascii")
            return b"!<arch>\n" + header + payload + (b"\n" if len(payload) % 2 else b"")
        (runtime / "libsimple_native_all.a").write_bytes(archive("native") if archive_magic else b"!<thin>\n")
        hosted = runtime / "deps/libspl_hosted_runtime-fixture.rlib"
        hosted.write_bytes(archive("hosted"))
        backfill_file = runtime / "libsimple_compiler_backfill.a"
        if backfill:
            backfill_file.write_bytes(archive("backfill"))
        (runtime / "hosted-runtime.env").write_text(
            f"schema=simple-bootstrap-hosted-runtime-authority-v1\nstatus=frozen\nrelative_path=deps/{hosted.name}\nsha256={digest(hosted)}\n")
        (runtime / "simple.inputs.sha256").write_text("schema=simple-bootstrap-seed-artifact-stamp-v2\n"
            f"inputs_fingerprint=fixture\nseed_sha256={seed_sha}\nnative_all_sha256={digest(runtime / 'libsimple_native_all.a')}\n"
            f"backfill_status={'present' if backfill else 'absent'}\n"
            f"backfill_sha256={digest(backfill_file) if backfill else 'absent'}\n")
        source_snapshot, runtime_snapshot = prov / "source-inputs-before.txt", prov / "runtime-admitted.txt"
        subprocess.run(["sh", "-ec", '. scripts/check/lib/bootstrap-stage3/authority.shs; '
            '. scripts/check/lib/bootstrap-stage3/command-snapshot.shs; bootstrap_stage3_source_snapshot "$1" "$PWD"; '
            'bootstrap_stage3_directory_snapshot "$2" "$3"', "sh", source_snapshot, runtime_snapshot, runtime],
            cwd=self.root, env=self.env, check=True)
        sanity = prov / "sanity.env"
        sanity.write_text("schema=simple-bootstrap-sanity-evidence-v1\n")
        admission = candidate.parent / "admission.env"
        admission.write_text(f"""schema=simple-bootstrap-stage2-admission-v2
status=admitted
candidate_path={candidate}
candidate_sha256={sha}
runtime_authority_path={runtime}
runtime_snapshot_path={runtime_snapshot}
runtime_snapshot_sha256={digest(runtime_snapshot)}
source_snapshot_sha256={digest(source_snapshot)}
hosted_runtime_sha256={digest(hosted)}
sanity_evidence_path={sanity}
sanity_evidence_sha256={digest(sanity)}
""")
        subprocess.run(["sh", "scripts/bootstrap/phase2-runtime-binding.shs", "publish", candidate,
                        runtime, base / "phase2-runtime-capsules"], cwd=self.root, env=self.env,
                       check=True, stdout=subprocess.DEVNULL)
        parent = base / "stage2" / self.matrix.name / "stage2-provenance.receipt"
        parent.parent.mkdir(parents=True)
        parent.write_text("schema=simple-bootstrap-stage2-parent-provenance-v1\nauthority=explicit-full-bootstrap-stage2-trust-root\n"
            f"candidate_sha256={sha}\nadmission_receipt_sha256={digest(admission)}\nsource_snapshot_sha256={digest(source_snapshot)}\n")
        self.summary.write_text(self.summary.read_text().replace("a" * 64, sha))
        if continuation_fixture:
            self.summary.write_text(self.summary.read_text() +
                                    f"target_source_snapshot_sha256={digest(source_snapshot)}\n"
                                    f"tool_input_identity_sha256={'a' * 64}\n")
        self.rejection.write_text(self.rejection.read_text().replace("a" * 64, sha) + f"candidate={candidate}\n")
        return candidate, runtime / "simple"

    def test_retention_requires_manual_opt_in_and_real_frozen_lineage(self):
        self.make_cli_log().write_text("[codegen] 1/2 rss_mib=2 elapsed_s=1 module=private\n")
        candidate, seed = self.make_bound_candidate()
        output = self.root / "github-output"
        output.touch()
        temp = self.root / "runner-temp"
        temp.mkdir()
        env = dict(RETAIN_REJECTED_STAGE2="1", GITHUB_EVENT_NAME="push", RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output))
        self.step(**env)
        self.assertEqual(list(temp.iterdir()), [])
        shutil.rmtree(self.matrix)
        env["GITHUB_EVENT_NAME"] = "workflow_dispatch"
        self.step(**dict(env, RETAIN_REJECTED_STAGE2="0"))
        self.assertEqual(list(temp.iterdir()), [])
        shutil.rmtree(self.matrix)
        self.step(**env)
        package = temp / "stage2-rejected-123-2"
        self.assertEqual({p.name for p in package.iterdir()}, {"simple.rejected", "diagnostic.sdn"})
        retained = package / "simple.rejected"
        self.assertEqual(retained.read_bytes(), candidate.read_bytes())
        self.assertFalse(retained.stat().st_mode & 0o111)
        receipt = (package / "diagnostic.sdn").read_text()
        self.assertIn('status: "REJECTED"\ndiagnostic_only: true\n', receipt)
        self.assertIn(hashlib.sha256(seed.read_bytes()).hexdigest(), receipt)
        self.assertIn(hashlib.sha256(candidate.read_bytes()).hexdigest(), receipt)
        self.assertIn(self.env["GITHUB_SHA"], receipt)
        self.assertNotIn(str(self.root), receipt)
        self.assertEqual(output.read_text(), "retained_stage2=true\n")
        shutil.rmtree(self.matrix)
        shutil.rmtree(package)
        output.write_text("")
        source = self.root / "src/compiler/example.spl"
        original = source.read_bytes()
        source.write_bytes(original + b"# modified\n")
        self.assertIn("stage2-candidate retention=unavailable", self.step(**env))
        self.assertEqual(list(temp.iterdir()), [])
        source.write_bytes(original)
        shutil.rmtree(self.matrix)
        seed.write_bytes(b"replacement")
        self.assertIn("stage2-candidate retention=unavailable", self.step(**env))
        self.assertEqual(list(temp.iterdir()), [])
        self.assertEqual(output.read_text(), "")

    def test_runtime_retention_is_separate_manual_opt_in(self):
        self.make_cli_log().write_text("[codegen] 1/2 rss_mib=2 elapsed_s=1 module=private\n")
        candidate, _ = self.make_bound_candidate(backfill=True)
        output = self.root / "github-output"
        output.touch()
        temp = self.root / "runner-temp"
        temp.mkdir()
        env = dict(RETAIN_REJECTED_STAGE2="1", RETAIN_REJECTED_STAGE2_RUNTIME="1",
                   GITHUB_EVENT_NAME="workflow_dispatch", RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output))
        self.step(**dict(env, GITHUB_EVENT_NAME="push"))
        self.assertEqual(list(temp.iterdir()), [])
        shutil.rmtree(self.matrix)
        self.step(**dict(env, RETAIN_REJECTED_STAGE2="0"))
        self.assertEqual(list(temp.iterdir()), [])
        shutil.rmtree(self.matrix)
        self.step(**env)
        runtime = temp / "stage2-rejected-runtime-123-2"
        expected = {"runtime-diagnostic.sdn", "libsimple_native_all.a", "libsimple_compiler_backfill.a",
                    "libspl_hosted_runtime-fixture.rlib"}
        self.assertEqual({p.name for p in runtime.iterdir()}, expected)
        manifest = (runtime / "runtime-diagnostic.sdn").read_text()
        self.assertIn('status: "REJECTED"\ndiagnostic_only: true\n', manifest)
        self.assertIn(hashlib.sha256(candidate.read_bytes()).hexdigest(), manifest)
        self.assertIn(self.env["GITHUB_SHA"], manifest)
        self.assertNotIn(str(self.root), manifest)
        for name in expected - {"runtime-diagnostic.sdn"}:
            archive = runtime / name
            self.assertTrue(archive.read_bytes().startswith(b"!<arch>\n"))
            self.assertIn(hashlib.sha256(archive.read_bytes()).hexdigest(), manifest)
            self.assertFalse(archive.stat().st_mode & 0o111)
        self.assertEqual(output.read_text(), "retained_stage2=true\nretained_stage2_runtime=true\n")

    def test_runtime_retention_refuses_thin_archive_without_hiding_candidate(self):
        self.make_cli_log().write_text("[codegen] 1/2 rss_mib=2 elapsed_s=1 module=private\n")
        self.make_bound_candidate(archive_magic=False)
        output = self.root / "github-output"
        output.touch()
        temp = self.root / "runner-temp"
        temp.mkdir()
        text = self.step(RETAIN_REJECTED_STAGE2="1", RETAIN_REJECTED_STAGE2_RUNTIME="1",
                         GITHUB_EVENT_NAME="workflow_dispatch", RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output))
        self.assertIn("stage2-runtime retention=unavailable", text)
        self.assertEqual({p.name for p in temp.iterdir()}, {"stage2-rejected-123-2"})
        self.assertEqual(output.read_text(), "retained_stage2=true\n")

    def test_runtime_copy_rejects_budget_and_indirect_or_changed_leaves(self):
        candidate, seed = self.make_bound_candidate()
        digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
        capsule = self.matrix.parents[1] / "phase2-runtime-capsules" / digest(candidate)
        native = capsule / "libsimple_native_all.a"
        original = native.read_bytes()
        spec = importlib.util.spec_from_file_location("reporter", REPO / REPORT)
        reporter = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(reporter)
        values = reporter.selected(reporter.read_records(capsule / "phase2-runtime-capsule.env", 32768),
                                   {"schema", "artifact_layout", "status", "compiler_sha256", "capsule_identity_sha256",
                                    "native_all_sha256", "hosted_authority_receipt_sha256", "seed_authority_stamp_sha256"})
        source = reporter.selected(reporter.read_records(candidate.parent / "admission.env", 32768),
                                   {"source_snapshot_sha256"})
        temp = self.root / "runner-temp"
        temp.mkdir()
        output = self.root / "github-output"
        output.touch()
        args = (capsule, values, digest(candidate), source["source_snapshot_sha256"],
                digest(seed), "123", "2", self.env["GITHUB_SHA"], temp)
        with patch.dict(os.environ, {"GITHUB_OUTPUT": str(output)}):
            # Real copies of verified fixture leaves, but a smaller aggregate
            # test budget forces refusal partway through the two-file copy.
            with patch.object(reporter, "RUNTIME_BUDGET", len(original) + 1):
                with self.assertRaises(ValueError):
                    reporter.retain_runtime(*args)
            self.assertEqual(list(temp.iterdir()), [])
            self.assertEqual(output.read_text(), "")
            # Bypass the fixture's immutable mode only to model corruption;
            # the actual source/capsule identity is unchanged.
            capsule.chmod(0o700)
            native.chmod(0o600)
            native.write_bytes(original[:-1] + b"x")
            with self.assertRaises(ValueError):
                reporter.retain_runtime(*args)
            native.unlink()
            native.symlink_to(seed)
            with self.assertRaises(ValueError):
                reporter.retain_runtime(*args)
            native.unlink()
            native.write_bytes(original)
            self.assertEqual(list(temp.iterdir()), [])
            self.assertEqual(output.read_text(), "")
            reporter.retain_runtime(*args)
            runtime = temp / "stage2-rejected-runtime-123-2"
            self.assertEqual({p.name for p in runtime.iterdir()},
                             {"runtime-diagnostic.sdn", "libsimple_native_all.a", "libspl_hosted_runtime-fixture.rlib"})

    def test_runtime_retention_pins_receipt_after_actual_resolve(self):
        candidate, _ = self.make_bound_candidate()
        digest = hashlib.sha256(candidate.read_bytes()).hexdigest()
        capsule = self.matrix.parents[1] / "phase2-runtime-capsules" / digest
        receipt = capsule / "phase2-runtime-capsule.env"
        spec = importlib.util.spec_from_file_location("reporter", REPO / REPORT)
        reporter = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(reporter)
        temp = self.root / "runner-temp"
        temp.mkdir()
        output = self.root / "github-output"
        output.touch()
        actual = subprocess.check_output

        def replace_after_resolve(argv, *args, **kwargs):
            result = actual(argv, *args, **kwargs)
            if "scripts/bootstrap/phase2-runtime-binding.shs" in argv:
                receipt.chmod(0o600)
                receipt.write_bytes(receipt.read_bytes() + b"# replacement after resolve\n")
            return result

        old = Path.cwd()
        try:
            os.chdir(self.root)
            with patch.dict(os.environ, {"RUNNER_TEMP": str(temp), "GITHUB_OUTPUT": str(output),
                                         "RETAIN_REJECTED_STAGE2_RUNTIME": "1"}), \
                    patch.object(reporter.subprocess, "check_output", side_effect=replace_after_resolve):
                with self.assertRaises(ValueError):
                    reporter.retain_candidate(self.matrix, str(candidate), digest, "123", "2", self.env["GITHUB_SHA"])
            self.assertEqual(list(temp.iterdir()), [])
            self.assertEqual(output.read_text(), "")
        finally:
            os.chdir(old)

    def test_same_run_continuation_requires_manual_exact_timeout_and_retained_cache(self):
        self.make_cli_log().write_text("[codegen] 1/2 rss_mib=2 elapsed_s=1 module=private\n")
        candidate, _ = self.make_bound_candidate(continuation_fixture=True)
        sha = hashlib.sha256(candidate.read_bytes()).hexdigest()
        self.rejection.write_text(self.rejection.read_text().replace("verification_status=124", "verification_status=1"))
        probe = self.root / "continuation-probe"
        temp = self.root / "runner-temp"
        temp.mkdir()
        output = self.root / "github-output"
        output.touch()
        cached = self.fixture / "cache/compiler-tools/stage2" / sha / ("a" * 64) / "full-cli"
        cached.mkdir(parents=True)
        (cached / "retained.hir").write_bytes(b"retained fixture shard")
        shutil.copyfile(candidate, self.fixture / "verification/compiler.snapshot")
        env = dict(CONTINUE_REJECTED_STAGE2_TESTS="1", CONTINUATION_PROBE=str(probe),
                   GITHUB_EVENT_NAME="workflow_dispatch", RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output),
                   RETAIN_REJECTED_STAGE2="1")
        self.step(**dict(env, GITHUB_EVENT_NAME="push"))
        self.assertFalse(probe.exists())
        shutil.rmtree(self.matrix)
        text = self.step(**dict(env, CONTINUATION_TEST_LOG="1"))
        self.assertTrue(probe.exists())
        self.assertIn("stage2-continuation-cli-progress log=changed phase=mir done=7 total=20", text)
        self.assertIn("stage2-continuation-cli-cache hir_hits=5 hir_misses=3 hir_stores=2 hir_refused=1 hir_io_failed=0", text)
        self.assertNotIn("private-new", text)
        invocation = probe.read_text()
        self.assertIn(f"--source-root={self.root}\n", invocation)
        self.assertIn(f"--output={self.matrix.parents[1]}\n", invocation)
        self.assertIn("--platform=x86_64-unknown-linux-gnu\n--backend=llvm\n--strategy=normal\n", invocation)
        budget = int(next(line.split("=", 1)[1] for line in invocation.splitlines() if line.startswith("--timeout-seconds=")))
        self.assertGreater(budget, 0)
        self.assertLessEqual(budget, 5280)
        self.assertIn(f"threads=2 workers=1 internal={budget} campaign={budget}", invocation)
        self.assertTrue((self.matrix / "continuation-initial-summary.env").is_file())
        self.assertEqual(output.read_text(), "retained_stage2=true\n")
        # Running the reporter again cannot launch another continuation of
        # the same original matrix (the exclusive initial-summary marker).
        result = subprocess.run(["python3", REPORT, str(self.matrix)], cwd=self.root, text=True, capture_output=True,
                                env=dict(self.env, **env))
        self.assertEqual(result.returncode, 0)
        self.assertIn("stage2-continuation result=unavailable", result.stdout)
        self.assertEqual(probe.read_text(), invocation)

    def test_same_run_continuation_never_runs_without_verified_cache(self):
        self.make_cli_log().write_text("[codegen] 1/2 rss_mib=2 elapsed_s=1 module=private\n")
        candidate, _ = self.make_bound_candidate(continuation_fixture=True)
        sha = hashlib.sha256(candidate.read_bytes()).hexdigest()
        self.rejection.write_text(self.rejection.read_text().replace("verification_status=124", "verification_status=1"))
        shutil.copyfile(candidate, self.fixture / "verification/compiler.snapshot")
        probe = self.root / "continuation-probe"
        temp = self.root / "runner-temp"
        temp.mkdir()
        output = self.root / "github-output"
        output.touch()
        text = self.step(CONTINUE_REJECTED_STAGE2_TESTS="1", CONTINUATION_PROBE=str(probe),
                         GITHUB_EVENT_NAME="workflow_dispatch", RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output))
        self.assertIn("stage2-continuation result=unavailable", text)
        self.assertFalse(probe.exists())
        self.assertFalse((self.matrix / "continuation-initial-summary.env").exists())
        # Even a real payload under another sole 64-hex namespace must not
        # trigger a cold retry of the original tool-input identity.
        shutil.rmtree(self.matrix)
        wrong = self.fixture / "cache/compiler-tools/stage2" / sha / ("b" * 64) / "full-cli"
        wrong.mkdir(parents=True)
        (wrong / "retained.hir").write_bytes(b"wrong tool identity")
        text = self.step(CONTINUE_REJECTED_STAGE2_TESTS="1", CONTINUATION_PROBE=str(probe),
                         GITHUB_EVENT_NAME="workflow_dispatch", RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output))
        self.assertIn("stage2-continuation result=unavailable", text)
        self.assertFalse(probe.exists())

    def test_same_run_continuation_gate_pass_still_preserves_smoke_failure(self):
        self.make_cli_log().write_text("[codegen] 1/2 rss_mib=2 elapsed_s=1 module=private\n")
        candidate, _ = self.make_bound_candidate(continuation_fixture=True)
        sha = hashlib.sha256(candidate.read_bytes()).hexdigest()
        self.rejection.write_text(self.rejection.read_text().replace("verification_status=124", "verification_status=1"))
        cached = self.fixture / "cache/compiler-tools/stage2" / sha / ("a" * 64) / "full-cli"
        cached.mkdir(parents=True)
        (cached / "retained.hir").write_bytes(b"retained fixture shard")
        shutil.copyfile(candidate, self.fixture / "verification/compiler.snapshot")
        probe = self.root / "continuation-probe"
        temp = self.root / "runner-temp"
        temp.mkdir()
        output = self.root / "github-output"
        output.touch()
        # The fixture exercises only reporter control flow. It never claims
        # that a real compiler or gate was executed by this unit test.
        text = self.step(CONTINUE_REJECTED_STAGE2_TESTS="1", CONTINUATION_PROBE=str(probe), CONTINUATION_TEST_RESULT="0",
                         GITHUB_EVENT_NAME="workflow_dispatch", RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output),
                         RETAIN_REJECTED_STAGE2="1", RETAIN_REJECTED_STAGE2_RUNTIME="1")
        self.assertIn("stage2-continuation result=PASS status=0 stage2_gate_only=true", text)
        self.assertEqual(list(temp.iterdir()), [])
        self.assertEqual(output.read_text(), "")

    def test_continuation_log_observation_never_reuses_old_or_indirect_progress(self):
        spec = importlib.util.spec_from_file_location("reporter", REPO / REPORT)
        reporter = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(reporter)
        log = self.root / "cli.log"
        log.write_text("[mir] 1/9 rss_mib=2 elapsed_s=1 module=private-old\n")
        before = reporter.cli_log_observation(log)
        output = io.StringIO()
        with redirect_stdout(output):
            os.utime(log, None)
            reporter.report_continuation_progress(log, before)
        self.assertEqual(output.getvalue(), "stage2-continuation-cli-progress log=unchanged phase=unobserved\n")
        log.write_text("[mir] 2/9 rss_mib=2 elapsed_s=1 module=private\n"
                       "[hir-cache] hits=4 misses=2 stores=1 refused=0 io_failed=0 reason=private dir=/private\n"
                       "native-post-mir-cache-hit-v2 module=private artifact=" + "a" * 64 + "\n"
                       "native-post-mir-cache-hit-v2 module=private artifact=invalid\n"
                       "[mir] 8/9 rss_mib=2 elapsed_s=1 module=incomplete")
        output = io.StringIO()
        with redirect_stdout(output):
            reporter.report_continuation_progress(log, before)
        self.assertIn("log=changed phase=mir done=2 total=9", output.getvalue())
        self.assertIn("post_mir_v2_hit_records_tail=1", output.getvalue())
        self.assertNotIn("private", output.getvalue())
        self.assertNotIn("done=8", output.getvalue())
        log.unlink()
        log.symlink_to(self.root / "outside")
        (self.root / "outside").write_text("[mir] 6/9 rss_mib=2 elapsed_s=1 module=outside\n")
        output = io.StringIO()
        with redirect_stdout(output):
            reporter.report_continuation_progress(log, before)
        self.assertEqual(output.getvalue(), "stage2-continuation-cli-progress log=unavailable phase=unobserved\n")


@unittest.skipIf(os.name != "posix", "exercises the POSIX/linux self-hosted runtime workflow (bash, shebang scripts)")
class OrphanExtractionSmoke(unittest.TestCase):
    def test_gate_uses_provisioned_runtime_and_propagates_each_verdict(self):
        marker = "    - name: Check tracked orphan extractions\n"
        before, step = WORKFLOW.split(marker)
        self.assertIn("uses: actions/checkout@", before)
        self.assertNotIn("sparse-checkout:", before)
        self.assertIn("test -x bin/simple", before)
        step = step.split("\n    - name:")[0]
        self.assertNotIn("continue-on-error:", step)
        shell = textwrap.dedent(step.split("      run: |\n")[1])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            checks = root / "scripts/check"
            checks.mkdir(parents=True)
            for name in ("check-orphan-extractions.shs", "orphan_extraction_entry.spl"):
                shutil.copyfile(REPO / "scripts/check" / name, checks / name)
            runtime = root / "bin/simple"
            runtime.parent.mkdir()
            runtime.write_text("""#!/bin/sh
set -eu
test "$#" = 3
test "$1" = run
test "$2" = "$PWD/scripts/check/orphan_extraction_entry.spl"
test "$3" = --
echo "$VERDICT"
exit "$STATUS"
""")
            runtime.chmod(0o755)
            for status, verdict in [(0, "PASS — tracked"), (1, "FAIL — orphan"),
                                    (2, "ERROR — nothing was checked")]:
                with self.subTest(status=status):
                    run = subprocess.run(
                        ["bash", "-e", "-c", shell], cwd=root, capture_output=True,
                        text=True, timeout=10,
                        env=dict(os.environ, SIMPLE_BIN="/missing",
                                 VERDICT=verdict, STATUS=str(status)),
                    )
                    self.assertEqual(run.returncode, status, run.stderr)
                    self.assertEqual(run.stdout.strip(), verdict)


if __name__ == "__main__":
    unittest.main()

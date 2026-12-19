"""Synthetic pin/transport/guard fixtures; no real compiler or artifact is qualified."""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

SPEC = importlib.util.spec_from_file_location("single_unit", Path(__file__).parents[1] / "prepare-msvc-single-unit-diagnostic.py")
OWNER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(OWNER)


def metadata_rows(pins):
    run = dict(id=pins["run"], head_sha=pins["source"], repository={"full_name": pins["repo"]},
               path=pins["workflow"], event="workflow_dispatch", run_attempt=1, status="completed", conclusion="failure")
    row = dict(id=pins["artifact"], name=pins["name"], expired=False, digest=pins["zip_digest"],
               size_in_bytes=pins["zip_bytes"], workflow_run={"id": pins["run"], "head_sha": pins["source"]})
    return run, dict(total_count=1, artifacts=[row])


def fixture_payload():
    files = {OWNER.CLI_LOG: b"SYNTHETIC CLI FIXTURE " + OWNER.REFUSAL,
             OWNER.RUNNER_LOG: b"SYNTHETIC RUNNER FIXTURE " + OWNER.REFUSAL}
    pins = dict(OWNER.PINS, source="e" * 40, members=2, member_bytes=sum(map(len, files.values())))
    rows = dict(schema="msvc-bootstrap-retention-v1", status="COMPLETE", source=pins["source"])
    for index, (path, data) in enumerate(files.items()):
        prefix = "entry.%06d." % index
        rows.update({prefix + "state": "RETAINED", prefix + "path": path, prefix + "bytes": len(data), prefix + "sha256": OWNER.sha(data)})
    rows.update({"count.files": 2, "count.bytes": pins["member_bytes"]})
    manifest = "".join(key + ": " + json.dumps(value) + "\n" for key, value in rows.items()).encode()
    pins.update(manifest=OWNER.sha(manifest), cli=OWNER.sha(files[OWNER.CLI_LOG]), runner=OWNER.sha(files[OWNER.RUNNER_LOG]))
    pins["combined"] = OWNER.sha(b"compiler_cli_build.log\n" + files[OWNER.CLI_LOG] + b"\ntest_runner_build.log\n" + files[OWNER.RUNNER_LOG])
    return pins, files, manifest


class WiringTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="single-unit-wiring-")
        self.root = Path(self.temp.name).resolve()
        self.assertEqual(self.root.parent, Path(tempfile.gettempdir()).resolve())
        self.assertTrue(self.root.name.startswith("single-unit-wiring-"))
        self.addCleanup(self.temp.cleanup)
        self.workspace = self.root / "workspace with spaces"
        self.workspace.mkdir()
        self.pins, self.files, self.manifest = fixture_payload()
        self.current = "a" * 40

    def write_tree(self, root):
        root.mkdir()
        (root / "retention.sdn").write_bytes(self.manifest)
        for rel, data in self.files.items():
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        return root

    def prepare(self):
        run, artifacts = metadata_rows(self.pins)
        run_path, artifacts_path = self.root / "run.json", self.root / "artifacts.json"
        run_path.write_text(json.dumps(run))
        artifacts_path.write_text(json.dumps(artifacts))
        args = SimpleNamespace(workspace=str(self.workspace), current_source=self.current,
                               run_json=str(run_path), artifacts_json=str(artifacts_path), github_env=str(self.root / "github.env"))
        OWNER.metadata_command(args)
        directory = OWNER.owner(self.workspace)
        self.write_tree(directory / "download")
        OWNER.restore(args)
        return directory, args

    def test_defaults_and_producer_only_guard(self):
        for enabled, producer in (("false", "false"), ("false", "true"), ("true", "true")):
            OWNER.inputs(enabled, producer, "1")
        for enabled, producer in (("true", "false"), ("False", "true"), ("1", "true")):
            with self.subTest(enabled=enabled, producer=producer), self.assertRaises(ValueError):
                OWNER.inputs(enabled, producer, "1")
        self.assertFalse(OWNER.owner(self.workspace).exists())

    def test_diagnostic_requires_explicit_one_job(self):
        OWNER.inputs("true", "true", "1")
        for jobs in ("2", "64", "", "01"):
            with self.subTest(jobs=jobs), self.assertRaises(ValueError):
                OWNER.inputs("true", "true", jobs)
        for jobs in ("1", "2", "64"):
            OWNER.inputs("false", "true", jobs)

    def test_metadata_accepts_only_exact_failed_historical_run(self):
        run, artifacts = metadata_rows(OWNER.PINS)
        OWNER.metadata(run, artifacts)
        for key, value in (("head_sha", "b" * 40), ("path", "other.yml"), ("run_attempt", 2),
                           ("conclusion", "success"), ("status", "in_progress"), ("event", "push")):
            bad = dict(run, **{key: value})
            with self.subTest(key=key), self.assertRaises(ValueError):
                OWNER.metadata(bad, artifacts)

    def test_metadata_rejects_artifact_identity_tamper_and_ambiguity(self):
        run, artifacts = metadata_rows(OWNER.PINS)
        for key, value in (("id", 9), ("expired", True), ("digest", "sha256:" + "0" * 64), ("size_in_bytes", 1)):
            bad = copy.deepcopy(artifacts)
            bad["artifacts"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                OWNER.metadata(run, bad)
        for bad in (dict(artifacts, total_count=2), dict(total_count=2, artifacts=artifacts["artifacts"] * 2)):
            with self.assertRaises(ValueError):
                OWNER.metadata(run, bad)

    def test_exact_member_closure_and_tampered_bytes(self):
        root = self.write_tree(self.root / "download")
        combined = OWNER.verified_tree(root, self.pins)
        self.assertEqual(OWNER.sha(combined), self.pins["combined"])
        path = root / OWNER.CLI_LOG
        path.write_bytes(b"x" * path.stat().st_size)
        with self.assertRaisesRegex(ValueError, "bytes/SHA"):
            OWNER.verified_tree(root, self.pins)

    def test_unlisted_empty_directory_is_rejected_without_unbounded_walk(self):
        root = self.write_tree(self.root / "download")
        (root / "not-in-manifest").mkdir()
        with self.assertRaisesRegex(ValueError, "unexpected historical evidence directory"):
            OWNER.verified_tree(root, self.pins)

    def test_download_manifest_pin_is_not_replaceable(self):
        root = self.write_tree(self.root / "download")
        (root / "retention.sdn").write_bytes(b"invented receipt")
        with self.assertRaisesRegex(ValueError, "manifest SHA"):
            OWNER.verified_tree(root, self.pins)

    def test_restore_exports_only_request_transport_then_activation_is_local(self):
        with mock.patch.dict(OWNER.PINS, self.pins):
            directory, args = self.prepare()
            transport = Path(args.github_env).read_text()
            self.assertEqual(transport, "MSVC_SINGLE_UNIT_REQUEST=" + (directory / "request.sdn").as_posix() + "\n")
            self.assertNotIn("SIMPLE_BINARY", transport)
            self.assertNotIn("BOOTSTRAP_PHASE_C_SINGLE_UNIT_DIAGNOSTIC=", transport)
            activated = OWNER.activation(directory / "request.sdn", self.workspace, self.current, "1" * 64, "stage2", "x86_64-pc-windows-msvc")
            self.assertEqual(activated["BOOTSTRAP_PHASE_C_SINGLE_UNIT_DIAGNOSTIC"], "1")
            self.assertEqual(activated["BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_SHA256"], self.pins["combined"])
            self.assertIn("workspace with spaces", activated["BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_LOG"])

    def test_activation_rejects_old_compiler_source_and_wrong_platform(self):
        with mock.patch.dict(OWNER.PINS, self.pins):
            directory, _ = self.prepare()
            for source, compiler, phase, platform in ((self.current, OWNER.OLD_COMPILER, "stage2", "x86_64-pc-windows-msvc"),
                    ("b" * 40, "1" * 64, "stage2", "x86_64-pc-windows-msvc"),
                    (self.current, "1" * 64, "stage1", "x86_64-pc-windows-msvc"),
                    (self.current, "1" * 64, "stage2", "x86_64-pc-windows-gnu")):
                with self.subTest(source=source, phase=phase, platform=platform), self.assertRaises(ValueError):
                    OWNER.activation(directory / "request.sdn", self.workspace, source, compiler, phase, platform)

    def test_activation_detects_mutation_after_acquisition(self):
        with mock.patch.dict(OWNER.PINS, self.pins):
            directory, _ = self.prepare()
            (directory / "normal-mir-refusals.log").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "refusal bytes changed"):
                OWNER.activation(directory / "request.sdn", self.workspace, self.current, "1" * 64, "stage3", "x86_64-pc-windows-msvc")

    def link(self, path, target, directory=False):
        try:
            path.symlink_to(target, target_is_directory=directory)
        except OSError as error:
            self.skipTest("native symlink privilege unavailable: " + str(error))

    def test_evidence_rejects_dangling_explicit_leaf(self):
        directory = OWNER.owner(self.workspace)
        directory.mkdir()
        self.link(directory / "request.sdn", self.root / "absent")
        with self.assertRaisesRegex(ValueError, "reparse"):
            OWNER.evidence(SimpleNamespace(workspace=str(self.workspace), github_output=str(self.root / "output")))
        self.assertFalse((self.root / "output").exists())

    def test_evidence_rejects_reparse_ancestor_of_missing_member(self):
        directory = OWNER.owner(self.workspace)
        directory.mkdir()
        outside = self.root / "outside"
        outside.mkdir()
        self.link(directory / "download", outside, True)
        with self.assertRaisesRegex(ValueError, "reparse"):
            OWNER.evidence(SimpleNamespace(workspace=str(self.workspace), github_output=str(self.root / "output")))
        self.assertFalse((self.root / "output").exists())

    def test_partial_regular_evidence_is_marked_partial_not_admission(self):
        directory = OWNER.owner(self.workspace)
        directory.mkdir()
        (directory / "metadata.sdn").write_text("fixture: true\n")
        output = self.root / "output"
        OWNER.evidence(SimpleNamespace(workspace=str(self.workspace), github_output=str(output)))
        self.assertEqual(output.read_text(), "safe=true\n")
        receipt = OWNER.read_sdn(directory / "evidence-check.sdn")
        self.assertEqual(receipt["status"], "PARTIAL")
        self.assertEqual(receipt["role"], "diagnostic-not-admission")

    def test_row_rejects_changed_expected_prior_log_before_compiler_launch(self):
        bash = Path("C:/Program Files/Git/bin/bash.exe")
        if not bash.is_file():
            self.skipTest("Windows Git Bash owner fixture")
        helper = Path(__file__).parents[2] / "bootstrap/phase-c-backend-commands.shs"
        prior = self.root / "prior.log"
        prior.write_bytes(OWNER.REFUSAL)
        script = '''set -eu
. "$1"
BOOTSTRAP_PHASE_C_SINGLE_UNIT_DIAGNOSTIC=1
BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_LOG=$2
BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_SHA256=$3
hash_stream() { sha256sum | awk '{print $1}'; }
bootstrap_tree_rss_row_cap_enter() { return 0; }
bootstrap_tree_rss_row_cap_leave() { return 0; }
run_matrix_task() { printf '%s\\n' launched; }
bootstrap_phase_c_run_tool_build cranelift compiler_cli_build /fixture/compiler /fixture/entry /fixture/output /fixture/cache 1
'''
        bad = subprocess.run([str(bash), "--noprofile", "--norc", "-c", script, "fixture", helper.as_posix(), prior.as_posix(), "0" * 64], capture_output=True, text=True, timeout=60)
        self.assertEqual(bad.returncode, 2, bad.stdout + bad.stderr)
        self.assertIn("pinned prior MIR refusal bytes changed", bad.stderr)
        self.assertNotIn("launched", bad.stdout)
        good = subprocess.run([str(bash), "--noprofile", "--norc", "-c", script, "fixture", helper.as_posix(), prior.as_posix(), OWNER.sha(prior.read_bytes())], capture_output=True, text=True, timeout=60)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        self.assertIn("launched", good.stdout)

    def test_publication_hold_requires_successful_full_matrix_and_exact_hold_marker(self):
        bash = Path("C:/Program Files/Git/bin/bash.exe")
        if not bash.is_file():
            self.skipTest("Windows Git Bash owner fixture")
        helper = Path(__file__).parents[2] / "bootstrap/phase-c-backend-commands.shs"
        summaries = (("overall=DIAGNOSTIC_PASS\nadmission_hold=monitored-single-unit-diagnostic\n", 0, True),
                     ("overall=PASS\n", 0, False), ("overall=FAIL\nadmission_hold=monitored-single-unit-diagnostic\n", 1, False),
                     ("overall=DIAGNOSTIC_PASS\n", 0, False),
                     ("overall=DIAGNOSTIC_PASS\nadmission_hold=monitored-single-unit-diagnostic\n", 1, False),
                     ("overall=DIAGNOSTIC_PASS\noverall=DIAGNOSTIC_PASS\nadmission_hold=monitored-single-unit-diagnostic\n", 0, False),
                     ("overall=DIAGNOSTIC_PASS=extra\nadmission_hold=monitored-single-unit-diagnostic\n", 0, False),
                     ("overall=DIAGNOSTIC_PASS\nadmission_hold=monitored-single-unit-diagnostic=extra\n", 0, False))
        for index, (text, status, expected) in enumerate(summaries):
            (self.root / (str(index) + ".env")).write_text(text)
        script = '''set -eu
. "$1"
for pair in 0:0 1:0 2:1 3:0 4:1 5:0 6:0 7:0; do
  file=${pair%:*}; status=${pair#*:}
  if bootstrap_phase_c_is_publication_hold "$status" "$2/$file.env"; then printf '%s:held\\n' "$file"; else printf '%s:not-held\\n' "$file"; fi
done
'''
        result = subprocess.run([str(bash), "--noprofile", "--norc", "-c", script, "fixture", helper.as_posix(), self.root.as_posix()], capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), [str(i) + (":held" if item[2] else ":not-held") for i, item in enumerate(summaries)])

    def test_controller_diagnostic_cannot_advance_even_if_stage2_command_returns_zero(self):
        bash = Path("C:/Program Files/Git/bin/bash.exe")
        if not bash.is_file():
            self.skipTest("Windows Git Bash controller fixture")
        controller = Path(__file__).parents[1] / "windows-msvc-producer-controller.shs"
        pinned = self.workspace / "pinned with spaces"
        (pinned / "scripts/bootstrap").mkdir(parents=True)
        (pinned / ".bootstrap-pinned-sha").write_text(self.current + "\n")
        # Explicit command double, not compiler/Hello evidence. It verifies the
        # controller transports a request without activating execution selectors.
        (pinned / "scripts/bootstrap/bootstrap-windows.sh").write_text('''#!/bin/sh
set -eu
test -n "$BOOTSTRAP_PHASE_C_SINGLE_UNIT_REQUEST"
test -z "${BOOTSTRAP_PHASE_C_SINGLE_UNIT_DIAGNOSTIC+x}"
printf '%s\\n' transport-only > transport-fixture.txt
exit 0
''')
        request = self.workspace / "request.sdn"
        request.write_text("fixture: true\n")
        (self.workspace / "build/msvc-producer-controller").mkdir(parents=True)
        env = {key: value for key, value in os.environ.items() if not key.startswith("BOOTSTRAP_PHASE_C_") and key != "MSVC_SINGLE_UNIT_REQUEST"}
        env.update(MSVC_SINGLE_UNIT_DIAGNOSTIC="1", MSVC_SINGLE_UNIT_REQUEST=request.as_posix(), MSVC_PINNED_ROOT=pinned.as_posix(),
                   GITHUB_SHA=self.current, SIMPLE_WINDOWS_BOOTSTRAP_JOBS="1")
        for jobs in ("2", "64"):
            env["SIMPLE_WINDOWS_BOOTSTRAP_JOBS"] = jobs
            denied_jobs = subprocess.run([str(bash), "--noprofile", "--norc", controller.as_posix(), "build"], cwd=self.workspace, env=env,
                                         capture_output=True, text=True, timeout=60)
            self.assertEqual(denied_jobs.returncode, 64)
            self.assertFalse((pinned / "transport-fixture.txt").exists())
        env["SIMPLE_WINDOWS_BOOTSTRAP_JOBS"] = "1"
        result = subprocess.run([str(bash), "--noprofile", "--norc", controller.as_posix(), "build"], cwd=self.workspace, env=env,
                                capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 95, result.stdout + result.stderr)
        self.assertIn("P3 planner not invoked", result.stderr)
        self.assertEqual((pinned / "transport-fixture.txt").read_text(), "transport-only\n")
        hold = OWNER.read_sdn(self.workspace / "build/msvc-producer-controller/single-unit-diagnostic-hold.sdn")
        self.assertEqual(hold["status"], "HELD")
        self.assertEqual(hold["source"], self.current)
        env["MSVC_SINGLE_UNIT_DIAGNOSTIC"] = "0"
        denied = subprocess.run([str(bash), "--noprofile", "--norc", controller.as_posix(), "build"], cwd=self.workspace, env=env,
                                capture_output=True, text=True, timeout=60)
        self.assertEqual(denied.returncode, 64)

    def test_workflow_keeps_approved_producer_publication_off_for_diagnostic(self):
        workflow = (Path(__file__).parents[3] / ".github/workflows/windows-build.yml").read_text(encoding="utf-8")
        for name in ("Qualify and package canonical MSVC P3", "Upload qualified MSVC P3 producer"):
            section = workflow.split("- name: " + name, 1)[1].split("- name:", 1)[0]
            self.assertIn("!inputs.single_unit_diagnostic", section)
        verifier = (Path(__file__).parents[2] / "bootstrap/bootstrap-phase-verification.shs").read_text(encoding="utf-8")
        self.assertNotRegex(verifier, r"(?m)^\s*(?:export\s+)?BOOTSTRAP_VERIFY_DIAGNOSTIC=1(?:\s|$)")

    def test_canonical_hello_verifier_refusal_prevents_activation(self):
        bash = Path("C:/Program Files/Git/bin/bash.exe")
        if not bash.is_file():
            self.skipTest("Windows Git Bash canonical-owner fixture")
        helper = Path(__file__).parents[2] / "bootstrap/phase-c-backend-commands.shs"
        # Canonical callback double deliberately REFUSES; this does not stand in
        # for real Hello evidence. Assert its exact call and fail-closed order.
        script = '''set -eu
. "$1"
BOOTSTRAP_PHASE_C_SINGLE_UNIT_REQUEST=$2/request.sdn
phase=stage2; target_c_platform=x86_64-pc-windows-msvc
compiler=$2/current-parent.exe; source_root=$2/source
manifest_value() { case "$1" in sanity_evidence_path) printf '%s\\n' "$2/sanity.env" ;; sanity_evidence_sha256) printf '%s\\n' fixture-hash ;; esac; }
hash_file() { printf '%s\\n' fixture-hash; }
bootstrap_stage3_verify_sanity_evidence_receipt() {
  test "$#" = 5
  test "$4" = "$compiler"
  test "$5" = "$source_root"
  printf '%s\\n' canonical-hello-refused
  return 1
}
python() { printf '%s\\n' FORBIDDEN-ACTIVATION; return 99; }
status=0
bootstrap_phase_c_activate_single_unit_request || status=$?
test "$status" = 2
test -z "${BOOTSTRAP_PHASE_C_SINGLE_UNIT_DIAGNOSTIC+x}"
'''
        result = subprocess.run([str(bash), "--noprofile", "--norc", "-c", script, "fixture", helper.as_posix(), self.root.as_posix()], capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("canonical-hello-refused", result.stdout)
        self.assertNotIn("FORBIDDEN-ACTIVATION", result.stdout)


def _native_selector_result_complete(expected, result):
    return (expected > 0 and result.testsRun == expected and not result.skipped and
            not result.expectedFailures and result.wasSuccessful())


@unittest.skipUnless(os.name == "nt" and Path("C:/Program Files/Git/bin/bash.exe").is_file(),
                     "requires native Windows Python and real Git Bash")
class NativeSelectorProtocolTests(unittest.TestCase):
    """Real subprocess transport with synthetic identity data, never compiler admission."""

    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix="selector-wire-")
        cls.root = Path(cls.temp.name).resolve(strict=True)
        if cls.root.parent != Path(tempfile.gettempdir()).resolve(strict=True) or not cls.root.name.startswith("selector-wire-"):
            raise RuntimeError("fixture escaped its owned temporary parent")
        cls.repo = Path(__file__).resolve().parents[3]
        cls.helper = cls.repo / "scripts/check/prepare-msvc-single-unit-diagnostic.py"
        cls.current = subprocess.check_output(["git", "-C", str(cls.repo), "rev-parse", "HEAD"], text=True, timeout=30).strip()
        cls.workspace = cls.root / "workspace café 世界 with spaces"
        cls.workspace.mkdir()
        cls.pins, files, manifest = fixture_payload()
        run, artifacts = metadata_rows(cls.pins)
        run_path, artifact_path = cls.root / "run.json", cls.root / "artifacts.json"
        run_path.write_text(json.dumps(run), newline="\n")
        artifact_path.write_text(json.dumps(artifacts), newline="\n")
        args = SimpleNamespace(workspace=str(cls.workspace), current_source=cls.current,
                               run_json=str(run_path), artifacts_json=str(artifact_path), github_env=str(cls.root / "github.env"))
        with mock.patch.dict(OWNER.PINS, cls.pins):
            OWNER.metadata_command(args)
            cls.directory = OWNER.owner(cls.workspace)
            download = cls.directory / "download"
            download.mkdir()
            (download / "retention.sdn").write_bytes(manifest)
            for rel, data in files.items():
                path = download / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            OWNER.restore(args)
        cls.request = cls.directory / "request.sdn"
        cls.compiler_identity = cls.root / "parent-identity.fixture-data"
        cls.compiler_identity.write_bytes(b"TRANSPORT IDENTITY DATA ONLY; NOT AN EXECUTABLE")
        cls.pins_path = cls.root / "pins.json"
        cls.pins_path.write_text(json.dumps(cls.pins), newline="\n")
        # Only fixture pin constants are replaced. The native child runs the
        # actual main/activation checks and byte writer; no compiler is executed.
        cls.launcher = cls.root / "native-owner-fixture.py"
        cls.launcher.write_text(
            "import importlib.util,json,pathlib,sys\n"
            "path,pins,override=sys.argv[1:4]\n"
            "spec=importlib.util.spec_from_file_location('wire_owner',path)\n"
            "owner=importlib.util.module_from_spec(spec);spec.loader.exec_module(owner)\n"
            "owner.PINS.clear();owner.PINS.update(json.loads(pathlib.Path(pins).read_text()))\n"
            "if override!='-':\n"
            " values=json.loads(pathlib.Path(override).read_text())\n"
            " owner.activation=lambda *args: values\n"
            "sys.argv=[path,*sys.argv[4:]]\n"
            "raise SystemExit(owner.main())\n", newline="\n")
        cls.sequence = 0
        cls.valid = cls.producer()
        if cls.valid.returncode:
            raise RuntimeError(cls.valid.stderr.decode("utf-8", errors="replace"))

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    @classmethod
    def producer(cls, current=None, override=None):
        override_path = "-"
        if override is not None:
            path = cls.root / "writer-negative-values.json"
            path.write_text(json.dumps(override), newline="\n")
            override_path = str(path)
        return subprocess.run(
            [sys.executable, str(cls.launcher), str(cls.helper), str(cls.pins_path), override_path, "activate",
             "--request", str(cls.request), "--workspace", str(cls.workspace), "--current-source", current or cls.current,
             "--source-root", str(cls.repo), "--compiler", str(cls.compiler_identity),
             "--compiler-sha", OWNER.sha(cls.compiler_identity.read_bytes()), "--phase", "stage2",
             "--platform", "x86_64-pc-windows-msvc"], capture_output=True, timeout=40)

    @classmethod
    def parser(cls, wire, broken_capture=False):
        cls.sequence += 1
        source = (cls.repo / "scripts/bootstrap/phase-c-backend-commands.shs").read_bytes()
        start = source.index(b"  pcb_request_count=0", source.index(b"bootstrap_phase_c_activate_single_unit_request()"))
        last = b'  [ "$pcb_request_count" = 3 ] || return 2'
        end = source.index(last, start) + len(last)
        block = source[start:end]
        # Execute the actual production parse span, not a hand-copied parser or
        # the surrounding compiler/Hello/admission flow. Preserve LF bytes.
        script = (b'#!/bin/bash\nset -u\npcb_request_activation=$(cat "$WIRE")\n'
                  b'printf "%s" "$pcb_request_activation" > "$CAPTURE"\nprobe_parser() {\n' + block +
                  b'\n}\nprobe_parser\nstatus=$?\nif [ "$status" = 0 ]; then\n'
                  b'printf "%s\\0%s\\0%s" "$BOOTSTRAP_PHASE_C_SINGLE_UNIT_DIAGNOSTIC" '
                  b'"$BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_LOG" "$BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_SHA256"\nfi\nexit "$status"\n')
        assert block in script and b"\r\n" not in script
        prefix = cls.root / ("parse-%s" % cls.sequence)
        wire_path, capture = prefix.with_suffix(".wire"), prefix.with_suffix(".capture")
        wire_path.write_bytes(wire)
        script_path = prefix.with_suffix(".shs")
        script_path.write_bytes(script)
        env = {k: v for k, v in os.environ.items() if not k.startswith("BOOTSTRAP_PHASE_C_")}
        env.update(WIRE=wire_path.as_posix(), CAPTURE=capture.as_posix(),
                   source_root=(cls.root if broken_capture else cls.repo).as_posix())
        result = subprocess.run(["C:/Program Files/Git/bin/bash.exe", "--noprofile", "--norc", str(script_path)],
                                env=env, capture_output=True, timeout=40)
        return result, capture.read_bytes()

    def test_native_utf8_lf_frame_and_actual_bash_exports(self):
        wire = self.valid.stdout
        self.assertEqual(self.valid.stderr, b"")
        self.assertNotIn(b"\r", wire)
        self.assertEqual(wire.count(b"\n"), 3)
        self.assertIn("café 世界".encode("utf-8"), wire)
        result, captured = self.parser(wire)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, b"")
        expected = [b"1", (self.directory / "normal-mir-refusals.log").as_posix().encode("utf-8"), self.pins["combined"].encode()]
        self.assertEqual(result.stdout.split(b"\0"), expected)
        self.assertEqual(captured, wire.rstrip(b"\n"))

    def test_nonzero_guards_and_later_invalid_value_emit_no_partial_frame(self):
        bad_source = self.producer(current="0" * 40)
        self.assertEqual(bad_source.returncode, 2)
        self.assertEqual(bad_source.stdout, b"")
        self.assertIn(b"current source/parent compiler identity mismatch", bad_source.stderr)
        original = self.request.read_bytes()
        try:
            self.request.write_bytes(original.replace(self.current.encode(), b"0" * 40))
            bad_request = self.producer()
            self.assertEqual(bad_request.returncode, 2)
            self.assertEqual(bad_request.stdout, b"")
            self.assertIn(b"diagnostic request source mismatch", bad_request.stderr)
        finally:
            self.request.write_bytes(original)
        # Writer-only negative injection: actual identity checks still run, but
        # the activation value provider supplies an invalid second value.
        invalid = self.producer(override={"BOOTSTRAP_PHASE_C_SINGLE_UNIT_DIAGNOSTIC": "1",
                                         "BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_LOG": "invalid\rvalue",
                                         "BOOTSTRAP_PHASE_C_PRIOR_MIR_REFUSAL_SHA256": self.pins["combined"]})
        self.assertEqual(invalid.returncode, 2)
        self.assertEqual(invalid.stdout, b"")
        self.assertIn(b"invalid environment transport", invalid.stderr)

    def test_cr_unknown_and_oversize_frames_stay_rejected_with_bounded_exact_evidence(self):
        frames = (self.valid.stdout.replace(b"=1\n", b"=1\r\n", 1),
                  b"UNEXPECTED_SELECTOR=\xff\n", b"UNEXPECTED_SELECTOR=" + b"x" * 70000 + b"\n")
        for wire in frames:
            with self.subTest(length=len(wire)):
                result, captured = self.parser(wire)
                self.assertEqual(result.returncode, 2)
                self.assertIn(b"phase C request returned an unexpected selector", result.stderr)
                values = {}
                for line in result.stderr.decode("utf-8").splitlines():
                    if ": " in line:
                        key, value = line.split(": ", 1)
                        values[key] = json.loads(value)
                self.assertEqual(values["schema"], "phase-c-selector-failure-capture-v1")
                self.assertIn("not raw producer stdout", values["scope"])
                self.assertEqual(bytes.fromhex(values["prefix_hex"]), captured[:65536])
                self.assertEqual(values["retained_bytes"], min(len(captured), 65536))
                self.assertEqual(values["observed_at_least"], min(len(captured), 65537))
                self.assertEqual(values["truncated"], len(captured) > 65536)
                self.assertEqual(values["total_known"], len(captured) <= 65536)
                self.assertEqual(values["total_bytes"], len(captured) if len(captured) <= 65536 else "unknown")

    def test_secondary_capture_failure_keeps_original_refusal_status(self):
        result, _ = self.parser(b"UNEXPECTED_SELECTOR=1\n", broken_capture=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn(b"phase C request returned an unexpected selector", result.stderr)
        self.assertIn(b"prepare-msvc-single-unit-diagnostic.py", result.stderr)

    def test_required_runner_refuses_empty_partial_skipped_and_nonpassing_results(self):
        result = unittest.TestResult()
        result.testsRun = 1
        self.assertTrue(_native_selector_result_complete(1, result))
        self.assertFalse(_native_selector_result_complete(0, result))
        self.assertFalse(_native_selector_result_complete(2, result))
        for attribute in ("skipped", "expectedFailures", "failures", "errors", "unexpectedSuccesses"):
            with self.subTest(attribute=attribute):
                values = getattr(result, attribute)
                values.append((self, "fixture result"))
                self.assertFalse(_native_selector_result_complete(1, result))
                values.clear()


if __name__ == "__main__":
    if sys.argv[1:] == ["--native-selector-protocol"]:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(NativeSelectorProtocolTests)
        expected = suite.countTestCases()
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not _native_selector_result_complete(expected, result):
            print("required native selector suite incomplete or nonpassing: expected=%s run=%s skipped=%s" %
                  (expected, result.testsRun, len(result.skipped)), file=sys.stderr)
            sys.exit(1)
        sys.exit(0)
    else:
        unittest.main()

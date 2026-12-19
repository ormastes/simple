"""Filesystem/controller fixtures only; these do not qualify a native compiler."""
import hashlib
from contextlib import contextmanager
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

SPEC = importlib.util.spec_from_file_location("retention", Path(__file__).parents[1] / "retain-windows-msvc-bootstrap.py")
OWNER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(OWNER)


class RetentionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="msvc-retention-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.workspace = self.root / "workspace"
        self.workspace.mkdir()
        self.desc = {"source": "a" * 40}
        for key in ("build_root", "evidence_root", "bootstrap_cache_root", "native_cache_root", "cargo_target_root", "pinned_root"):
            path = self.root / key
            path.mkdir()
            self.desc[key] = str(path)

    def collector(self, **kwargs):
        return OWNER.Collector(self.workspace, self.desc, "payload", **kwargs)

    def test_critical_log_survives_matrix_entry_exhaustion(self):
        build = Path(self.desc["build_root"])
        matrix = build / "stage2-compiler-tests" / OWNER.TARGET
        matrix.mkdir(parents=True)
        for index in range(6):
            (matrix / str(index)).mkdir()
        log = build / "stage2-compiler-tests.log"
        log.write_bytes(b"failing task")
        sha = self.desc["source"]
        (Path(self.desc["pinned_root"]) / ".bootstrap-pinned-sha").write_text(sha)
        self.desc.update(schema="msvc-retention-roots-v1", target=OWNER.TARGET,
                         matrix_root=str(matrix), matrix_log=str(log))
        descriptor = self.workspace / "roots.sdn"
        OWNER.write_sdn(descriptor, self.desc, self.workspace)
        args = SimpleNamespace(workspace=self.workspace, descriptor=descriptor,
                               source=sha, mode="critical", github_output=None)
        collector = OWNER.Collector(self.workspace, self.desc, "critical", max_entries=5)
        with mock.patch.object(OWNER.subprocess, "check_output", return_value=sha), \
                mock.patch.object(OWNER, "Collector", return_value=collector):
            OWNER.collect(args)
        self.assertGreater(collector.counts["omissions"], 0)
        self.assertEqual((collector.destination / log.name).read_bytes(), b"failing task")
        self.assertEqual(OWNER.read_sdn(collector.destination / "retention.sdn")["status"], "PARTIAL")

    def collect_controller_fixture(self, mode, max_entries, *, with_rejection=False, with_admitted=False, dangling_admitted=False):
        build = Path(self.desc["build_root"])
        matrix = build / "stage2-compiler-tests" / OWNER.TARGET
        matrix.mkdir(parents=True, exist_ok=True)
        for index in range(9):
            (matrix / str(index)).mkdir(exist_ok=True)
        verification = matrix / "verification"
        verification.mkdir()
        (verification / "summary.env").write_bytes(b"task=matrix|result=FAIL")
        (verification / "detail.log").write_bytes(b"matrix task output")
        if with_rejection:
            (matrix / "rejection.env").write_bytes(b"status=rejected")
        stage2 = build / "stage2" / OWNER.TARGET
        stage2.mkdir(parents=True)
        (stage2 / "simple.exe").write_bytes(b"stage2 candidate")
        admitted = build / "stage3" / OWNER.TARGET / "stage2-admitted"
        admitted.mkdir(parents=True)
        (admitted / "admission.env").write_bytes(b"stage2 metadata")
        if with_admitted:
            (build / "windows-stage3-planner-admission-v2.env").write_bytes(b"planner receipt")
            (admitted / "simple.exe").write_bytes(b"receipt-bound stage2 candidate")
        if dangling_admitted:
            (admitted / "simple.exe").symlink_to("missing-simple.exe")
        log = build / "stage2-compiler-tests.log"
        diagnostics = [log, build / "bootstrap-progress.state", build / "bootstrap-build-progress.events"]
        for path in diagnostics:
            path.write_text(path.name)
        controller = self.workspace / "build" / "msvc-producer-controller"
        controller.mkdir(parents=True, exist_ok=True)
        descriptor = controller / "retention-roots.sdn"
        projection = controller / "projection.env"
        projection.write_text("build_root=" + str(build))
        (controller / "nested").mkdir()
        (controller / "nested" / "projection.env").write_bytes(b"other")
        sha = self.desc["source"]
        (Path(self.desc["pinned_root"]) / ".bootstrap-pinned-sha").write_text(sha)
        self.desc.update(schema="msvc-retention-roots-v1", target=OWNER.TARGET,
                         matrix_root=str(matrix), matrix_log=str(log))
        OWNER.write_sdn(descriptor, self.desc, self.workspace)
        args = SimpleNamespace(workspace=self.workspace, descriptor=descriptor,
                               source=sha, mode=mode, github_output=None)
        collector = OWNER.Collector(self.workspace, self.desc, mode, max_entries=max_entries)
        with mock.patch.object(OWNER.subprocess, "check_output", return_value=sha), \
                mock.patch.object(OWNER, "Collector", return_value=collector):
            OWNER.collect(args)
        if mode == "critical":
            for path in diagnostics:
                self.assertEqual((collector.destination / path.name).read_bytes(), path.read_bytes())
        for path in (descriptor, projection):
            self.assertEqual((collector.destination / "controller" / path.name).read_bytes(), path.read_bytes())
        return collector

    def assert_controller_survives_exhaustion(self, mode):
        collector = self.collect_controller_fixture(mode, 5)
        self.assertEqual(collector.counts["visited"], 5)
        self.assertGreater(collector.counts["omissions"], 0)
        self.assertEqual(OWNER.read_sdn(collector.destination / "retention.sdn")["status"], "PARTIAL")

    def test_critical_controller_survives_matrix_exhaustion(self):
        self.assert_controller_survives_exhaustion("critical")

    def test_payload_controller_survives_tree_exhaustion(self):
        self.assert_controller_survives_exhaustion("payload")

    def test_critical_matrix_receipts_survive_tree_exhaustion(self):
        collector = self.collect_controller_fixture("critical", 7, with_rejection=True)
        matrix = collector.destination / "matrix"
        self.assertEqual((matrix / "verification" / "summary.env").read_bytes(), b"task=matrix|result=FAIL")
        self.assertEqual((matrix / "rejection.env").read_bytes(), b"status=rejected")
        self.assertGreater(collector.counts["omissions"], 0)
        self.assertEqual(OWNER.read_sdn(collector.destination / "retention.sdn")["status"], "PARTIAL")

    def test_payload_stage2_candidate_survives_tree_exhaustion(self):
        collector = self.collect_controller_fixture("payload", 4)
        build = collector.destination / "build_root"
        self.assertEqual((build / "stage2" / OWNER.TARGET / "simple.exe").read_bytes(), b"stage2 candidate")
        self.assertEqual((build / "stage3" / OWNER.TARGET / "stage2-admitted" / "admission.env").read_bytes(), b"stage2 metadata")
        self.assertGreater(collector.counts["omissions"], 0)
        self.assertEqual(OWNER.read_sdn(collector.destination / "retention.sdn")["status"], "PARTIAL")

    def test_payload_prefers_receipt_bound_stage2_candidate(self):
        collector = self.collect_controller_fixture("payload", 4, with_admitted=True)
        build = collector.destination / "build_root"
        admitted = build / "stage3" / OWNER.TARGET / "stage2-admitted"
        self.assertEqual((admitted / "simple.exe").read_bytes(), b"receipt-bound stage2 candidate")
        self.assertEqual((admitted / "admission.env").read_bytes(), b"stage2 metadata")
        self.assertFalse((build / "stage2" / OWNER.TARGET / "simple.exe").exists())

    @unittest.skipIf(os.name == "nt", "fixture requires permission to create a symlink")
    def test_payload_falls_back_from_dangling_admitted_stage2(self):
        collector = self.collect_controller_fixture("payload", 5, dangling_admitted=True)
        build = collector.destination / "build_root"
        self.assertEqual((build / "stage2" / OWNER.TARGET / "simple.exe").read_bytes(), b"stage2 candidate")
        self.assertGreater(collector.counts["omissions"], 0)
        fields = OWNER.read_sdn(collector.destination / "retention.sdn")
        self.assertEqual(fields["status"], "PARTIAL")
        admitted = Path(self.desc["build_root"]) / "stage3" / OWNER.TARGET / "stage2-admitted" / "simple.exe"
        states = [fields[key.replace(".logical", ".state")] for key, value in fields.items()
                  if key.endswith(".logical") and value == str(admitted)]
        self.assertEqual(states, ["MISSING"])

    def test_stage3_resume_planner_survives_tree_exhaustion(self):
        collector = self.collect_controller_fixture("payload", 5, with_admitted=True)
        build = collector.destination / "build_root"
        planner = build / "windows-stage3-planner-admission-v2.env"
        self.assertEqual(planner.read_bytes(), b"planner receipt")
        self.assertGreater(collector.counts["omissions"], 0)

    def test_priority_files_are_copied_once(self):
        collector = self.collect_controller_fixture("critical", 100)
        self.assertEqual((collector.destination / "controller" / "nested" / "projection.env").read_bytes(), b"other")
        self.assertEqual((collector.destination / "matrix" / "verification" / "detail.log").read_bytes(), b"matrix task output")
        self.assertEqual(collector.counts["files"], 8)
        self.assertEqual(OWNER.read_sdn(collector.destination / "retention.sdn")["status"], "COMPLETE")

    def test_unreadable_staged_controller_does_not_authorize_upload(self):
        self.assert_staged_access_required(directory=True)

    def test_unreadable_staged_file_does_not_authorize_upload(self):
        self.assert_staged_access_required(directory=False)

    def assert_staged_access_required(self, directory):
        controller = self.workspace / "build" / "msvc-producer-controller"
        controller.mkdir(parents=True)
        descriptor = controller / "cargo-retention-roots.sdn"
        sha = self.desc["source"]
        OWNER.write_sdn(descriptor, dict(schema="msvc-retention-roots-v1",
                        scope="workspace-cargo-only", target=OWNER.TARGET, source=sha,
                        cargo_target_root=self.desc["cargo_target_root"]), self.workspace)
        output = self.workspace / "github-output"
        args = SimpleNamespace(workspace=self.workspace, descriptor=descriptor,
                               source=sha, mode="critical", github_output=output)
        staged = self.workspace / ".msvc-retention" / "critical" / "controller"
        target = staged if directory else staged / descriptor.name
        owner, method = (OWNER.os, "scandir") if directory else (Path, "open")
        original = getattr(owner, method)

        def denied(path, *args, **kwargs):
            if Path(path) == target and (directory or args[:1] == ("rb",)):
                raise PermissionError("cannot verify staged controller")
            return original(path, *args, **kwargs)

        with mock.patch.object(OWNER.subprocess, "check_output", return_value=sha), \
                mock.patch.object(owner, method, denied):
            with self.assertRaisesRegex(PermissionError, "cannot verify staged controller"):
                OWNER.collect(args)
        self.assertTrue((staged / descriptor.name).is_file())
        self.assertFalse(output.exists())

    def test_regular_bytes_and_hash_preserve_source(self):
        source = Path(self.desc["build_root"]) / "object.obj"
        source.write_bytes(b"real produced bytes")
        collector = self.collector()
        collector.copy(source, Path("build/object.obj"))
        collector.finish()
        receipt = OWNER.read_sdn(collector.destination / "retention.sdn")
        self.assertEqual(receipt["status"], "COMPLETE")
        self.assertEqual(receipt["entry.000000.sha256"], hashlib.sha256(source.read_bytes()).hexdigest())
        self.assertEqual((collector.destination / "build/object.obj").read_bytes(), source.read_bytes())

    def link(self, path, target, directory=False):
        try:
            path.symlink_to(target, target_is_directory=directory)
        except OSError as error:
            self.skipTest("native symlink privilege unavailable: " + str(error))

    def test_authorized_reachable_cas_and_unrelated_not_copied(self):
        data = b"owned CAS payload"
        sha = hashlib.sha256(data).hexdigest()
        cas = Path(self.desc["bootstrap_cache_root"]) / "cas/objects/sha256" / sha[:2] / sha[2:]
        cas.parent.mkdir(parents=True)
        cas.write_bytes(data)
        (cas.parent / "unrelated").write_bytes(b"must not enumerate cache")
        link = Path(self.desc["build_root"]) / "native.obj"
        self.link(link, cas)
        collector = self.collector()
        collector.copy(link, Path("native.obj"))
        collector.finish()
        self.assertEqual(collector.counts["cas"], 1)
        self.assertEqual(collector.counts["files"], 1)
        self.assertFalse((collector.destination / "unrelated").exists())
        self.assertFalse((collector.destination / "native.obj").is_symlink())

    def test_outside_target_and_broken_link_are_explicit_partial(self):
        outside = self.root / "outside"
        outside.write_bytes(b"forbidden")
        source = Path(self.desc["build_root"])
        self.link(source / "outside", outside)
        self.link(source / "broken", self.root / "missing")
        collector = self.collector()
        collector.copy(source, Path("build"))
        collector.finish()
        self.assertEqual(collector.counts["errors"], 1)
        self.assertEqual(collector.counts["missing"], 1)
        self.assertEqual(OWNER.read_sdn(collector.destination / "retention.sdn")["status"], "PARTIAL")
        self.assertEqual(outside.read_bytes(), b"forbidden")

    def test_directory_cycle_rejected(self):
        source = Path(self.desc["build_root"])
        self.link(source / "cycle", source, True)
        collector = self.collector()
        collector.copy(source, Path("build"))
        self.assertEqual(collector.counts["errors"], 1)

    def test_output_reparse_refused_and_outside_preserved(self):
        outside = self.root / "outside"
        outside.mkdir()
        self.link(self.workspace / ".msvc-retention", outside, True)
        with self.assertRaisesRegex(ValueError, "reparse output"):
            self.collector()
        self.assertEqual(list(outside.iterdir()), [])

    def test_self_enumeration_refused(self):
        self.desc["build_root"] = str(self.workspace)
        with self.assertRaisesRegex(ValueError, "self enumeration"):
            self.collector()

    def test_missing_and_bound_never_complete(self):
        source = Path(self.desc["build_root"]) / "large"
        source.write_bytes(b"12345")
        collector = self.collector(max_bytes=4)
        collector.copy(source, Path("large"))
        collector.copy(source.parent / "missing", Path("missing"))
        collector.finish()
        self.assertEqual(collector.counts["omissions"], 1)
        self.assertEqual(collector.counts["missing"], 1)
        self.assertEqual(OWNER.read_sdn(collector.destination / "retention.sdn")["status"], "PARTIAL")

    def test_wrong_cas_digest_is_error(self):
        source = Path(self.desc["bootstrap_cache_root"]) / "cas/objects/sha256/aa" / ("b" * 62)
        source.parent.mkdir(parents=True)
        source.write_bytes(b"wrong")
        collector = self.collector()
        collector.copy(source, Path("object"))
        self.assertEqual(collector.counts["cas"], 0)
        self.assertEqual(collector.counts["errors"], 1)

    def test_rejected_fragments_are_charged_against_byte_bound(self):
        source = Path(self.desc["bootstrap_cache_root"]) / "cas/objects/sha256/aa" / ("b" * 62)
        source.parent.mkdir(parents=True)
        source.write_bytes(b"wrong")
        second = source.parent / ("c" * 62)
        second.write_bytes(b"other")
        collector = self.collector(max_bytes=7)
        collector.copy(source, Path("first"))
        collector.copy(second, Path("second"))
        collector.finish()
        receipt = OWNER.read_sdn(collector.destination / "retention.sdn")
        self.assertEqual(collector.counts["bytes"], 5)
        self.assertEqual(collector.counts["attempts"], 1)
        self.assertEqual(collector.counts["omissions"], 1)
        self.assertEqual(receipt["entry.000000.staged_bytes"], 5)
        self.assertEqual(receipt["entry.000000.staged_sha256"], hashlib.sha256(b"wrong").hexdigest())
        self.assertFalse((collector.destination / "second").exists())

    def test_opened_source_replacement_rejected_before_read(self):
        source = Path(self.desc["build_root"]) / "object"
        source.write_bytes(b"owned")
        outside = self.root / "outside"
        outside.write_bytes(b"outside-secret")
        original = Path.open

        def replaced(path, *args, **kwargs):
            return original(outside if path == source else path, *args, **kwargs)

        collector = self.collector()
        with mock.patch.object(Path, "open", replaced):
            collector.copy(source, Path("object"))
        self.assertEqual(collector.counts["errors"], 1)
        self.assertEqual(collector.counts["bytes"], 0)
        self.assertEqual((collector.destination / "object").read_bytes(), b"")

    def test_early_cargo_scope_retains_seed_without_pin_admission(self):
        controller = self.workspace / "build/msvc-producer-controller"
        controller.mkdir(parents=True)
        descriptor = controller / "cargo-retention-roots.sdn"
        OWNER.write_sdn(descriptor, {"schema": "msvc-retention-roots-v1", "scope": "workspace-cargo-only", "source": "a" * 40, "target": OWNER.TARGET, "cargo_target_root": self.desc["cargo_target_root"]}, self.workspace)
        seed = Path(self.desc["cargo_target_root"]) / OWNER.TARGET / "bootstrap/simple.exe"
        seed.parent.mkdir(parents=True)
        seed.write_bytes(b"fixture seed bytes, not native admission")
        args = SimpleNamespace(descriptor=str(controller / "absent.sdn"), fallback_descriptor=str(descriptor), source="a" * 40, workspace=str(self.workspace), mode="payload", github_output=None)
        with mock.patch.object(OWNER.subprocess, "check_output", return_value="a" * 40):
            OWNER.collect(args)
        receipt = OWNER.read_sdn(self.workspace / ".msvc-retention/payload/retention.sdn")
        self.assertEqual(receipt["status"], "PARTIAL")
        self.assertEqual(receipt["role"], "diagnostic-not-admission")
        self.assertEqual((self.workspace / ".msvc-retention/payload/cargo/simple.exe").read_bytes(), seed.read_bytes())
        self.assertTrue(any(value == "UNAVAILABLE" for value in receipt.values()))

    def test_empty_selected_cargo_outputs_are_explicit_missing(self):
        controller = self.workspace / "build/msvc-producer-controller"
        controller.mkdir(parents=True)
        descriptor = controller / "cargo-retention-roots.sdn"
        OWNER.write_sdn(descriptor, {"schema": "msvc-retention-roots-v1", "scope": "workspace-cargo-only", "source": "a" * 40, "target": OWNER.TARGET, "cargo_target_root": self.desc["cargo_target_root"]}, self.workspace)
        args = SimpleNamespace(descriptor=str(descriptor), fallback_descriptor=None, source="a" * 40, workspace=str(self.workspace), mode="payload", github_output=None)
        with mock.patch.object(OWNER.subprocess, "check_output", return_value="a" * 40):
            OWNER.collect(args)
        receipt = OWNER.read_sdn(self.workspace / ".msvc-retention/payload/retention.sdn")
        self.assertEqual(receipt["status"], "PARTIAL")
        self.assertIn("no selected Cargo exe/lib/sha256 outputs", receipt.values())

    def test_output_parent_is_rechecked_at_copy(self):
        collector = self.collector()
        outside = self.root / "outside"
        outside.mkdir()
        self.link(collector.destination / "redirected", outside, True)
        source = Path(self.desc["build_root"]) / "object"
        source.write_bytes(b"object")
        collector.copy(source, Path("redirected/object"))
        self.assertEqual(collector.counts["errors"], 1)
        self.assertFalse((outside / "object").exists())

    def test_source_changed_during_copy_is_not_retained_proof(self):
        source = Path(self.desc["build_root"]) / "object"
        source.write_bytes(b"before")
        collector = self.collector()
        original = hashlib.sha256

        class ChangedDigest:
            def __init__(self):
                self.digest = original()

            def update(self, data):
                self.digest.update(data)
                source.write_bytes(b"changed afterwards")

            def hexdigest(self):
                return self.digest.hexdigest()

        with mock.patch.object(OWNER.hashlib, "sha256", ChangedDigest):
            collector.copy(source, Path("object"))
        self.assertEqual(collector.counts["errors"], 1)
        self.assertEqual(collector.counts["files"], 0)

    def test_critical_truncation_is_explicit_partial(self):
        source = Path(self.desc["build_root"]) / "summary.env"
        source.write_bytes(b"123456789")
        collector = self.collector()
        collector.copy(source, Path("summary.env"), file_limit=4)
        collector.finish()
        receipt = OWNER.read_sdn(collector.destination / "retention.sdn")
        self.assertEqual(receipt["status"], "PARTIAL")
        self.assertEqual(receipt["entry.000000.state"], "TRUNCATED")
        self.assertEqual(receipt["entry.000000.source_bytes"], 9)
        self.assertEqual(source.read_bytes(), b"123456789")

    def test_oversized_log_keeps_failure_tail(self):
        source = Path(self.desc["build_root"]) / "stage2-compiler-tests.log"
        source.write_bytes(b"HEAD-" + b"x" * 20 + b"-FAILING-TAIL")
        collector = self.collector()
        collector.copy(source, Path("stage2-compiler-tests.log"), file_limit=13, tail=True)
        collector.finish()
        retained = (collector.destination / "stage2-compiler-tests.log").read_bytes()
        self.assertEqual(retained, b"-FAILING-TAIL")
        receipt = OWNER.read_sdn(collector.destination / "retention.sdn")
        self.assertEqual(receipt["entry.000000.state"], "TRUNCATED")
        self.assertEqual(receipt["entry.000000.window"], "tail")
        self.assertEqual(receipt["entry.000000.sha256"], hashlib.sha256(retained).hexdigest())
        self.assertEqual(receipt["status"], "PARTIAL")

    def test_cargo_and_failure_workflow_contract(self):
        root = Path(__file__).parents[3]
        workflow = (root / ".github/workflows/windows-build.yml").read_text(encoding="utf-8")
        controller = (root / "scripts/check/windows-msvc-producer-controller.shs").read_text(encoding="utf-8")
        self.assertIn('simple_bootstrap_storage_init "$root"', controller)
        self.assertIn('printf \'CARGO_TARGET_DIR=%s', controller)
        self.assertIn('actions/cache/restore@v4', workflow)
        self.assertIn('actions/cache/save@v4', workflow)
        self.assertIn('${{ env.CARGO_HOME }}/registry', workflow)
        self.assertIn('${{ env.CARGO_TARGET_DIR }}', workflow)
        steps = workflow.split("\n      - name: ")
        for mode in ("critical", "payload"):
            uploads = [step for step in steps if f"path: .msvc-retention/{mode}/" in step]
            self.assertEqual(len(uploads), 1, mode)
            self.assertIn("include-hidden-files: true", uploads[0])
        self.assertLess(workflow.index('Upload critical canonical MSVC evidence independently'), workflow.index('Package declared canonical MSVC bytes'))

    def test_empty_directories_consume_streamed_entry_budget(self):
        source = Path(self.desc["build_root"])
        for index in range(100):
            (source / str(index)).mkdir()
        collector = self.collector(max_entries=5)
        original = os.scandir
        yielded = []

        class CountedScan:
            def __init__(self, path):
                self.scan = original(path)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                self.scan.close()

            def __iter__(self):
                return self

            def __next__(self):
                entry = next(self.scan)
                yielded.append(entry.name)
                if len(yielded) > 5:
                    raise AssertionError("directory enumeration was not bounded/streamed")
                return entry

        with mock.patch.object(OWNER.os, "scandir", CountedScan):
            collector.copy(source, Path("build"))
        collector.finish()
        self.assertEqual(collector.counts["visited"], 5)
        self.assertEqual(collector.counts["files"], 0)
        self.assertEqual(len(yielded), 5)
        receipt = OWNER.read_sdn(collector.destination / "retention.sdn")
        self.assertEqual(receipt["status"], "PARTIAL")
        self.assertTrue(any("remaining directory entries unvisited" in str(value) for value in receipt.values()))

    def test_deep_empty_directories_report_depth_omission(self):
        source = Path(self.desc["build_root"])
        child = source
        for index in range(8):
            child /= str(index)
            child.mkdir()
        collector = self.collector(max_depth=2)
        collector.copy(source, Path("build"))
        collector.finish()
        self.assertEqual(collector.counts["visited"], 3)
        receipt = OWNER.read_sdn(collector.destination / "retention.sdn")
        self.assertEqual(receipt["status"], "PARTIAL")
        self.assertIn("depth budget", receipt.values())

    def test_wide_directory_at_depth_boundary_has_one_omission(self):
        source = Path(self.desc["build_root"])
        boundary = source / "boundary"
        boundary.mkdir()
        for index in range(100):
            (boundary / str(index)).mkdir()
        original = os.scandir
        yielded = []

        @contextmanager
        def counted(path):
            with original(path) as scan:
                def entries():
                    for entry in scan:
                        yielded.append(entry.name)
                        if len(yielded) > 2:
                            raise AssertionError("enumerated breadth past depth boundary")
                        yield entry
                yield entries()

        collector = self.collector(max_depth=1)
        with mock.patch.object(OWNER.os, "scandir", counted):
            collector.copy(source, Path("build"))
        collector.finish()
        self.assertEqual(collector.counts["visited"], 2)
        self.assertEqual(collector.counts["omissions"], 1)
        self.assertEqual(len(yielded), 2)
        receipt = OWNER.read_sdn(collector.destination / "retention.sdn")
        self.assertEqual(receipt["status"], "PARTIAL")
        self.assertEqual(collector.rows, 1)

    def test_seed_transport_normalizes_relative_and_absolute_paths(self):
        bash = Path("C:/Program Files/Git/bin/bash.exe")
        if not bash.is_file():
            self.skipTest("Windows Git Bash/cygpath transport fixture")
        workflow = (Path(__file__).parents[3] / ".github/workflows/windows-build.yml").read_text(encoding="utf-8")
        command = re.search(r'SIMPLE_BIN="\$\((cygpath -am "\$SEED")\)"', workflow)
        self.assertIsNotNone(command)
        seed = self.workspace / "seed with spaces.exe"
        seed.write_bytes(b"transport fixture only")
        for argument in (seed.name, seed.as_posix()):
            result = subprocess.run([str(bash), "--noprofile", "--norc", "-c", 'SEED=$1; ' + command.group(1), "fixture", argument], cwd=self.workspace, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip().casefold(), seed.as_posix().casefold())

    def test_unmatched_cargo_selection_consumes_streamed_budget(self):
        target = Path(self.desc["cargo_target_root"]) / OWNER.TARGET / "bootstrap"
        target.mkdir(parents=True)
        for index in range(100):
            (target / (str(index) + ".rmeta")).write_bytes(b"not selected")
        original = os.scandir
        yielded = []

        @contextmanager
        def counted(path):
            with original(path) as scan:
                def entries():
                    for entry in scan:
                        yielded.append(entry.name)
                        if len(yielded) > 5:
                            raise AssertionError("unbounded Cargo selection")
                        yield entry
                yield entries()

        collector = self.collector(max_entries=4)
        with mock.patch.object(OWNER.os, "scandir", counted):
            collector.selected_cargo(target)
        collector.finish()
        self.assertEqual(collector.counts["visited"], 4)
        self.assertEqual(len(yielded), 5)
        self.assertEqual(collector.counts["files"], 0)
        self.assertEqual(collector.counts["omissions"], 1)
        self.assertEqual(OWNER.read_sdn(collector.destination / "retention.sdn")["status"], "PARTIAL")


if __name__ == "__main__":
    unittest.main()

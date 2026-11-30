"""Mock-only binding/owner delegation. Inert MZ files are never executed.

Job observations are explicit test doubles, not native artifact qualification.
"""
import argparse
import contextlib
import importlib.util
import io
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

SPEC = importlib.util.spec_from_file_location("cmm_binding", Path(__file__).with_name("phase4-cmm-offline-binary-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)


class CurrentBuildBindingTests(unittest.TestCase):
    def fixture(self, root, profile="cmm_lsp", target="x86_64-pc-windows-gnu"):
        producer, output, aliases = root / "producer.fixture", root / "output.fixture", root / "aliases.fixture"
        producer.write_bytes(b"MZ inert producer identity fixture")
        aliases.write_bytes(b"mock alias receipt")
        entry = acceptance.ROOT / acceptance.PROFILE_ENTRIES[profile]
        command = [str(producer), "native-build"]
        for source in [acceptance.ROOT / p for p in acceptance.CURRENT_SOURCE_ROOTS] + [entry.parent]:
            command += ["--source", str(source)]
        command += ["--entry-closure", "--entry", str(entry), "--target", target, "--mode", "one-binary",
            "--runtime-bundle", "core-c-bootstrap", "--threads", "2", "--cache-dir",
            str(acceptance.ROOT / "build/phase4-tools/cache" / profile), "--output", str(output)]
        args = argparse.Namespace(source_revision="a" * 40, profile=profile, producer=producer, binary=output,
            materialization_receipt=aliases, target=target, build_argv=command,
            origin_run="https://github.com/ormastes/simple/actions/runs/123", evidence=root / "build.sdn")
        binding = {"source_revision": "a" * 40, "source_tree": "b" * 40,
            "source_blob_ids": {p: "c" * 40 for p in acceptance.CURRENT_SOURCE_PATHS},
            "materialization_receipt": str(aliases), "materialization_sha256": acceptance.digest(aliases)}
        return args, binding

    def mock_job(self, args, command, **kwargs):
        directory = Path(command[command.index("--output-parent") + 1])
        log = directory / "build.log"
        log.write_bytes(b"mock observed build log\n")
        args.binary.write_bytes(b"MZ inert output identity fixture")
        fields = {"schema": "simple-bounded-process-log-v1", "status": "complete", "reason": "child-exit", "raw_status": "0",
            "native_exit_status": "0", "helper_sha256": command[command.index("--helper-sha256") + 1],
            "process_group": "windows-job", "timeout_seconds": "2700", "root_exit_policy": "wait-job",
            "cleanup_status": "not-needed", "log_leaf": log.name, "log_sha256": acceptance.digest(log),
            "max_bytes": str(64 * 1024 * 1024), "term_grace_seconds": "1", "combined_stream": "stdout-stderr",
            "termination": "job-terminate", "artifact_limit": "none", "command_environment": "inherited",
            "bytes_captured": str(log.stat().st_size)}
        (directory / "runner.env").write_text("".join(k + "=" + v + "\n" for k, v in fields.items()))
        return SimpleNamespace(returncode=0)

    def build(self, args, binding, runner=None):
        runner = runner or (lambda command, **kw: self.mock_job(args, command, **kw))
        with patch.object(acceptance.Path, "cwd", return_value=acceptance.ROOT), \
                patch.object(acceptance, "os", SimpleNamespace(name="nt")), patch.object(acceptance, "current_source_binding", return_value=binding), \
                patch.object(acceptance.subprocess, "run", side_effect=runner) as launch:
            result = acceptance.run_current_build(args)
        return result, launch

    def validate(self, args, binding):
        with patch.object(acceptance.Path, "cwd", return_value=acceptance.ROOT), \
                patch.object(acceptance, "os", SimpleNamespace(name="nt")), patch.object(acceptance, "current_source_binding", return_value=binding):
            return acceptance.validate_current_build(args.binary.resolve(), args.profile, args.source_revision,
                acceptance.digest(args.binary), args.evidence, args.materialization_receipt, args.target)

    def test_observed_owner_argv_and_deadlines_are_bound(self):
        for profile in acceptance.PROFILE_ENTRIES:
            for target in acceptance.WINDOWS_TARGETS:
                with self.subTest(profile=profile, target=target), tempfile.TemporaryDirectory() as directory:
                    args, binding = self.fixture(Path(directory), profile, target)
                    result, launch = self.build(args, binding)
                    self.assertEqual(result, 0)
                    self.assertEqual(launch.call_count, 1)
                    command = launch.call_args.args[0]
                    self.assertEqual(command[command.index("--") + 1:], args.build_argv)
                    self.assertEqual(command[command.index("--timeout-seconds") + 1], "2700")
                    self.assertEqual(launch.call_args.kwargs["timeout"], 2720)
                    self.assertEqual(self.validate(args, binding)[0], binding)

    def test_exit_zero_copied_pe_and_arbitrary_logs_without_observation_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            args, binding = self.fixture(Path(directory))
            def forged(command, **kwargs):
                destination = Path(command[command.index("--output-parent") + 1])
                (destination / "build.log").write_text("arbitrary log")
                args.binary.write_bytes(b"MZ copied old inert fixture")
                return SimpleNamespace(returncode=0)
            self.assertEqual(self.build(args, binding, forged)[0], 1)
            row = acceptance.load_current_build_receipt(args.evidence)
            self.assertEqual(row["status"], "FAIL")
            self.assertIn("observed runner receipt missing", " ".join(row["failures"]))

    def test_public_caller_exit_finalize_is_not_an_action(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as failure:
            acceptance.main(["--binary", "unused", "--profile", "cmm_lsp", "--evidence", "unused.sdn", "--finalize-build-receipt", "--build-exit-status", "0"])
        self.assertEqual(failure.exception.code, 2)

    def test_wrong_entry_target_roots_and_threads_reject_before_launch(self):
        for option in ("--entry", "--target", "--source", "--threads"):
            with self.subTest(option=option), tempfile.TemporaryDirectory() as directory:
                args, binding = self.fixture(Path(directory))
                args.build_argv[args.build_argv.index(option) + 1] = "unexpected"
                with patch.object(acceptance, "os", SimpleNamespace(name="nt")), patch.object(acceptance, "current_source_binding", return_value=binding), \
                        patch.object(acceptance.subprocess, "run") as launch:
                    with self.assertRaises(AssertionError): acceptance.run_current_build(args)
                    launch.assert_not_called()

    def test_non_root_cwd_rejects_build_and_acceptance_before_binding(self):
        with tempfile.TemporaryDirectory() as directory:
            args, binding = self.fixture(Path(directory))
            with patch.object(acceptance.Path, "cwd", return_value=Path(directory)), \
                    patch.object(acceptance, "current_source_binding") as source, patch.object(acceptance.subprocess, "run") as launch:
                with self.assertRaisesRegex(AssertionError, "CWD differs"):
                    acceptance.run_current_build(args)
                with self.assertRaisesRegex(AssertionError, "CWD differs"):
                    acceptance.validate_current_build(args.binary, args.profile, args.source_revision,
                        "a" * 64, args.evidence, args.materialization_receipt, args.target)
                source.assert_not_called()
                launch.assert_not_called()

    def test_reordered_source_roots_reject_before_launch(self):
        with tempfile.TemporaryDirectory() as directory:
            args, binding = self.fixture(Path(directory))
            indices = [i + 1 for i, arg in enumerate(args.build_argv) if arg == "--source"]
            first, second = indices[:2]
            args.build_argv[first], args.build_argv[second] = args.build_argv[second], args.build_argv[first]
            with patch.object(acceptance.Path, "cwd", return_value=acceptance.ROOT), \
                    patch.object(acceptance, "os", SimpleNamespace(name="nt")), patch.object(acceptance, "current_source_binding", return_value=binding), \
                    patch.object(acceptance.subprocess, "run") as launch:
                with self.assertRaisesRegex(AssertionError, "source roots mismatch"):
                    acceptance.run_current_build(args)
                launch.assert_not_called()

    def test_exact_alias_classifier_is_used_and_dirty_alias_not_exempted(self):
        with tempfile.TemporaryDirectory() as directory:
            args, binding = self.fixture(Path(directory))
            reader = Mock()
            reader.parse_materialization.return_value = (binding["materialization_sha256"], [])
            blobs = "\n".join(["b" * 40] + ["c" * 40 for _ in acceptance.CURRENT_SOURCE_PATHS])
            actual = "\n".join("c" * 40 for _ in acceptance.CURRENT_SOURCE_PATHS)
            with patch.object(acceptance, "trusted_receipt_reader", return_value=reader), patch.object(acceptance, "git_output", side_effect=["a" * 40, blobs, actual]), \
                    patch.object(acceptance.subprocess, "run", return_value=SimpleNamespace(returncode=0)) as owner:
                acceptance.current_source_binding(args.source_revision, args.materialization_receipt)
                self.assertEqual(owner.call_args.args[0][2], "source-check")
            with patch.object(acceptance, "trusted_receipt_reader", return_value=reader), patch.object(acceptance, "git_output", return_value="a" * 40), \
                    patch.object(acceptance.subprocess, "run", side_effect=subprocess.CalledProcessError(1, "alias classifier")):
                with self.assertRaisesRegex(RuntimeError, "source alias classifier exit=1"): acceptance.current_source_binding(args.source_revision, args.materialization_receipt)

    def test_mutated_producer_log_alias_and_source_are_rejected(self):
        for changed in ("producer", "log", "alias", "source"):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory() as directory:
                args, binding = self.fixture(Path(directory))
                self.assertEqual(self.build(args, binding)[0], 0)
                if changed == "source": binding["source_tree"] = "d" * 40
                else:
                    path = args.producer if changed == "producer" else args.materialization_receipt if changed == "alias" else args.evidence.with_suffix(".build.artifacts") / "build.log"
                    path.write_bytes(path.read_bytes() + b"mutation")
                with self.assertRaisesRegex(AssertionError, "mismatch"): self.validate(args, binding)

    def test_outer_timeout_records_unknown_exit_and_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            args, binding = self.fixture(Path(directory))
            def timeout(command, **kwargs): raise subprocess.TimeoutExpired(command, 2720)
            self.assertEqual(self.build(args, binding, timeout)[0], 1)
            row = acceptance.load_current_build_receipt(args.evidence)
            self.assertIsNone(row["runner_exit_status"])
            self.assertEqual(row["status"], "FAIL")

    def test_historical_mode_rejects_current_identity_flags(self):
        with self.assertRaisesRegex(AssertionError, "explicit --current-build"):
            acceptance.main(["--binary", "unused", "--profile", "cmm_lsp", "--evidence", "unused.sdn", "--source-revision", "a" * 40])
        self.assertEqual(acceptance.SOURCE, "30ed3fe086ecf892a9f52a7f5b0b8cc5b382cc8e")
        self.assertEqual(acceptance.HASHES["cmm_lsp"], "2497cd6868685bef63582ee9b7b74669859f2e9875b65b58472e5c0191af766e")


if __name__ == "__main__": unittest.main()

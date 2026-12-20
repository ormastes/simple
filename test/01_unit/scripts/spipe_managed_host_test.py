"""Synthetic refusal controls for the managed SPipe host adapter."""
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[3] / "scripts/check/check-spipe-managed-host.py"
SPEC = importlib.util.spec_from_file_location("managed_spipe_host", SCRIPT)
ADAPTER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ADAPTER)


class ManagedSPipeHostTest(unittest.TestCase):
    def test_accepts_only_the_selected_ledger_profile_marker(self):
        for profile, marker in ADAPTER.LEDGER_MARKERS.items():
            stdout = b"ledger evidence\n" + marker + b"\n"
            self.assertTrue(ADAPTER.ledger_passed(profile, 0, stdout))
            traffic = (
                (1, stdout),
                (0, b""),
                (0, stdout + marker + b"\n"),
                (0, stdout + b"trailing output\n"),
                (0, stdout.replace(marker, b"PASS SPipe unrelated")),
            )
            for status, output in traffic:
                with self.subTest(status=status, output=output):
                    self.assertFalse(ADAPTER.ledger_passed(profile, status, output))
        self.assertFalse(ADAPTER.ledger_passed(
            "concurrence", 0, ADAPTER.LEDGER_MARKERS["settlement"] + b"\n"
        ))

    def test_published_binary_must_match_the_exact_task_receipt(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            binary = root / "spipe"
            receipt = root / "spipe.sdn"
            binary.write_bytes(b"artifact")
            digest = hashlib.sha256(b"artifact").hexdigest()
            rows = ["SIMPLE-BUILD-RESULT-1", "spipe", "1", "a" * 64, "linux",
                    "OK", "0", "0", "1", "1", "1", "spipe", digest]
            receipt.write_text("\n".join(rows) + "\n", encoding="utf-8")
            ADAPTER.verify_receipt(receipt, binary)
            with self.assertRaises(ValueError):
                ADAPTER.verify_receipt(receipt, binary, "spipe-dispatcher")
            binary.write_bytes(b"replacement")
            with self.assertRaises(ValueError):
                ADAPTER.verify_receipt(receipt, binary)

    def test_tls_rejects_missing_versioned_import_or_dependency(self):
        symbol = b"4: 0 0 FUNC GLOBAL DEFAULT UND SSL_connect@OPENSSL_3.0.0"
        dynamic = b"0 (NEEDED) [libssl.so.3]\n0 (NEEDED) [libcrypto.so.3]"
        with patch.object(ADAPTER, "pinned", return_value="/usr/bin/readelf"), patch.object(ADAPTER, "run", side_effect=[
            subprocess.CompletedProcess([], 0, symbol),
            subprocess.CompletedProcess([], 0, dynamic),
        ]):
            ADAPTER.verify_tls(Path("/usr/bin/readelf"), "digest", Path("spipe"))
        for symbols, libraries in ((b"", dynamic), (symbol, b"0 (NEEDED) [libssl.so.3]")):
            with self.subTest(symbols=symbols, libraries=libraries), patch.object(
                ADAPTER, "pinned", return_value="/usr/bin/readelf"
            ), patch.object(
                ADAPTER, "run", side_effect=[
                    subprocess.CompletedProcess([], 0, symbols),
                    subprocess.CompletedProcess([], 0, libraries),
                ],
            ), self.assertRaises(ValueError):
                ADAPTER.verify_tls(Path("/usr/bin/readelf"), "digest", Path("spipe"))

    def test_tls_rechecks_readelf_before_second_launch(self):
        with tempfile.TemporaryDirectory() as folder:
            readelf = Path(folder) / "readelf"
            readelf.write_bytes(b"tool")
            digest = hashlib.sha256(b"tool").hexdigest()

            def change_tool(*_args, **_kwargs):
                readelf.write_bytes(b"changed tool")
                return subprocess.CompletedProcess([], 0, b"symbol output")

            with patch.object(ADAPTER, "run", side_effect=change_tool) as launch:
                with self.assertRaisesRegex(ValueError, "supplied digest does not match"):
                    ADAPTER.verify_tls(readelf, digest, Path("spipe"))
            self.assertEqual(launch.call_count, 1)

    def test_git_source_members_must_match_the_review_revision(self):
        with tempfile.TemporaryDirectory() as folder:
            stage = Path(folder)
            member = "tracked.spl"
            content = b"val actual = 1\n"
            (stage / member).write_bytes(content)
            git = stage / "git-fixture"
            git.write_bytes(b"tool")
            git_sha = hashlib.sha256(b"tool").hexdigest()
            revision = "a" * 40
            git_blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content,
                                    usedforsecurity=False).hexdigest()
            tree_entry = f"100644 blob {git_blob}\t{member}".encode() + b"\0"
            for data in (content, b"val altered = 2\n"):
                (stage / member).write_bytes(data)
                with patch.object(ADAPTER, "run", side_effect=[
                    subprocess.CompletedProcess([], 0, revision + "\n"),
                    subprocess.CompletedProcess([], 0, tree_entry),
                ]):
                    if data == content:
                        ADAPTER.verify_git_inputs(stage, revision, stage, [member], git, git_sha)
                    else:
                        with self.assertRaisesRegex(ValueError, "staged source differs"):
                            ADAPTER.verify_git_inputs(stage, revision, stage, [member], git, git_sha)

    def test_resolution_receipt_binds_exact_source_host_and_cli(self):
        with tempfile.TemporaryDirectory() as folder:
            receipt = Path(folder) / "resolution-receipt.sdn"
            source, digest = "b" * 40, "a" * 64
            passing = "\n".join((
                "whole_test_cli_resolution:",
                "  schema: simple-whole-test-cli-resolution-v1",
                f'  source_commit: "{source}"',
                f'  compiler_source_commit: "{source}"',
                '  host_triple: "x86_64-unknown-linux-gnu"',
                f'  cli_digest: "{digest}"',
                "  compiler_phase_floor: 3",
                "  producer_phase: 3",
                "  status: resolved",
                "",
            ))
            receipt.write_text(passing)
            ADAPTER.verify_resolution_receipt(receipt, source, digest)
            invalid = [
                passing.replace(f'source_commit: "{source}"', f'source_commit: "{"c" * 40}"'),
                passing.replace("linux-gnu", "windows-msvc"),
                passing.replace(digest, "b" * 64),
                passing.replace("producer_phase: 3", "producer_phase: 2"),
                passing + "  status: blocked\n",
            ]
            for candidate in invalid:
                receipt.write_text(candidate)
                with self.assertRaises(ValueError):
                    ADAPTER.verify_resolution_receipt(receipt, source, digest)

    def test_execution_receipt_never_grants_acceptance_credit(self):
        with tempfile.TemporaryDirectory() as folder:
            result = Path(folder) / "host-ledger-result.sdn"
            for passed, outcome, status in ((True, "pass", 0), (False, "fail", 3)):
                ADAPTER.write_host_result(result, "a" * 40, "concurrence", status, passed,
                                          {"resolution_receipt": "b" * 64})
                fields = result.read_text().splitlines()
                self.assertEqual(fields.count("acceptance_credit: none"), 1)
                self.assertIn(f'host_check_outcome: "{outcome}"', fields)
                self.assertIn('source_scope: "selected-pinned-inventory"', fields)
                self.assertIn(f'ledger_exit: {status}', fields)
                self.assertIn(f'resolution_receipt_sha256: "{"b" * 64}"', fields)

    def test_dispatcher_receipt_pins_the_reviewed_submodule_and_has_no_acceptance_credit(self):
        with tempfile.TemporaryDirectory() as folder:
            result = Path(folder) / "submodule-dispatcher-result.sdn"
            ADAPTER.write_dispatcher_result(result, "a" * 40, 0, True, {"dispatcher": "b" * 64})
            fields = result.read_text().splitlines()
            self.assertIn("acceptance_credit: none", fields)
            self.assertIn('transport_outcome: "pass"', fields)
            self.assertIn(f'submodule_source_sha: "{ADAPTER.SUBMODULE_COMMIT}"', fields)
            self.assertIn(f'dispatcher_sha256: "{"b" * 64}"', fields)

    def test_dispatcher_tap_requires_exact_three_unskipped_cases(self):
        preamble = (
            b"TAP version 13\n"
            b"# Verified native CLI synthetic format fixture\n"
            b"# Subtest: first\nok 1 - first\n  ---\n  duration_ms: 1\n  ...\n"
            b"# Subtest: second\nok 2 - second\n"
            b"# Subtest: third\nok 3 - third\n"
            b"1..3\n"
        )
        footer = b"# tests 3\n# pass 3\n# fail 0\n# cancelled 0\n# skipped 0\n# todo 0\n"
        passing = preamble + footer
        self.assertTrue(ADAPTER.transport_passed(0, passing))
        for status, output in (
            (1, passing), (0, b""), (0, footer),
            (0, passing.replace(b"TAP version 13", b"TAP version 12")),
            (0, passing.replace(b"1..3\n", b"")),
            (0, passing.replace(b"1..3\n", b"1..3\n1..3\n")),
            (0, passing.replace(b"ok 2 - second", b"not ok 2 - second")),
            (0, passing.replace(b"ok 3 - third", b"ok 3 - third\nnot ok 4 - unexpected")),
            (0, passing.replace(b"ok 2 - second", b"ok 1 - second")),
            (0, passing.replace(b"ok 1 - first", b"ok 1 - first # SKIP")),
            (0, passing.replace(b"ok 2 - second", b"ok 2 - second # TODO later")),
            (0, passing.replace(b"tests 3", b"tests 0")),
            (0, passing.replace(b"skipped 0", b"skipped 1")),
            (0, passing.replace(b"todo 0", b"todo 1")), (0, passing + b"# pass 3\n"),
            (0, passing + b"# pass invalid\n"), (0, passing.replace(b"# cancelled 0\n", b"")),
        ):
            with self.subTest(status=status, output=output):
                self.assertFalse(ADAPTER.transport_passed(status, output))

    def test_dispatcher_inventory_uses_separate_fixed_git_source(self):
        args = SimpleNamespace(role="submodule-dispatcher", checkout="super",
                               source_revision="a" * 40, submodule_checkout="spipe")
        stage = Path("/stage")
        root = ["src/lib/owner.spl", ADAPTER.COMPILER]
        module = list(ADAPTER.SUBMODULE_FILES)
        with patch.object(ADAPTER, "verify_git_inputs") as verify:
            ADAPTER.verify_selected_inputs(args, stage, root + module, "git", "hash")
            self.assertEqual(verify.call_count, 2)
            verify.assert_any_call("spipe", ADAPTER.SUBMODULE_COMMIT, stage, module,
                                   "git", "hash", prefix=ADAPTER.SUBMODULE_ROOT)
            verify.assert_any_call("super", args.source_revision, stage, root, "git", "hash")
        for invalid in (root + module[:-1], root + module + [ADAPTER.DISPATCH_GATE]):
            with self.assertRaisesRegex(ValueError, "exact reviewed submodule"):
                ADAPTER.verify_selected_inputs(args, stage, invalid, "git", "hash")

    def test_dispatcher_git_mount_verifies_the_original_path_and_bytes(self):
        with tempfile.TemporaryDirectory() as folder:
            stage = Path(folder)
            member = ADAPTER.DISPATCH_GATE
            staged = stage / member
            staged.parent.mkdir(parents=True)
            git = stage / "git-fixture"
            git.write_bytes(b"tool")
            git_sha = hashlib.sha256(b"tool").hexdigest()
            original = member.removeprefix(ADAPTER.SUBMODULE_ROOT)
            content = b"test fixture bytes\n"
            digest = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content,
                                  usedforsecurity=False).hexdigest()
            tree = f"100644 blob {digest}\t{original}".encode() + b"\0"
            for data in (content, b"changed fixture bytes\n"):
                staged.write_bytes(data)
                with patch.object(ADAPTER, "run", side_effect=[
                    subprocess.CompletedProcess([], 0, ADAPTER.SUBMODULE_COMMIT + "\n"),
                    subprocess.CompletedProcess([], 0, tree),
                ]) as launch:
                    if data == content:
                        ADAPTER.verify_git_inputs(stage, ADAPTER.SUBMODULE_COMMIT, stage,
                                                  [member], git, git_sha, prefix=ADAPTER.SUBMODULE_ROOT)
                    else:
                        with self.assertRaisesRegex(ValueError, "staged source differs"):
                            ADAPTER.verify_git_inputs(stage, ADAPTER.SUBMODULE_COMMIT, stage,
                                                      [member], git, git_sha, prefix=ADAPTER.SUBMODULE_ROOT)
                    self.assertEqual(
                        [invocation.args[0][1:4] for invocation in launch.call_args_list],
                        [["--no-replace-objects", "-C", stage]] * 2,
                    )

    def test_unlisted_staged_import_is_refused(self):
        with tempfile.TemporaryDirectory() as folder:
            stage = Path(folder)
            listing = ["declared.spl"]
            (stage / listing[0]).touch()
            ADAPTER.verify_stage_layout(stage, listing)
            (stage / "unlisted.spl").touch()
            with self.assertRaisesRegex(ValueError, "unlisted file"):
                ADAPTER.verify_stage_layout(stage, listing)

    def test_worker_environment_preserves_managed_route(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            authority = root / "authority"
            authority.write_bytes(b"authority fixture")
            digest = hashlib.sha256(authority.read_bytes()).hexdigest()
            args = SimpleNamespace(role="host-ledger", tools=authority, snapshot=authority, readelf=authority,
                                   runtime=root, tools_sha=digest, snapshot_sha=digest,
                                   readelf_sha=digest)
            with patch.dict(os.environ, {"LD_PRELOAD": "/fictional/provider.so"}, clear=True):
                with self.assertRaisesRegex(ValueError, "loader and compiler search overrides"):
                    ADAPTER.admitted_env(args)
            overrides = {"SIMPLE_FILE_WORKERS": "0", "SIMPLE_PARSE_SHARDING": "1",
                         "SIMPLE_HIR_SHARDING": "1", "SIMPLE_MIR_SHARDING": "0",
                         "SIMPLE_LINK_OBJECTS": "external-provider",
                         "SIMPLE_NO_STUB_FALLBACK": "0", "SIMPLE_ALLOW_PHASED_DEBUG_BUILD": "1"}
            with patch.dict(os.environ, overrides, clear=True):
                actual = ADAPTER.admitted_env(args)
            self.assertEqual(actual["SIMPLE_FILE_WORKERS"], "1")
            self.assertEqual(actual["SIMPLE_NO_STUB_FALLBACK"], "1")
            self.assertEqual(actual["SIMPLE_NO_BOOTSTRAP_DELEGATE"], "1")
            untrusted = set(overrides) - {"SIMPLE_FILE_WORKERS", "SIMPLE_NO_STUB_FALLBACK"}
            self.assertTrue(untrusted.isdisjoint(actual))


if __name__ == "__main__":
    unittest.main()

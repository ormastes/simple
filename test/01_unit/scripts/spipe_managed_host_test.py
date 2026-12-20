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
    def test_accepts_only_one_positive_verdict_for_the_requested_spec(self):
        spec = ADAPTER.SPECS[0]
        stage = Path("/attempt/source")
        passing = f"SPEC FILE VERDICT: {spec} outcome=OK executed=2 passed=2 failed=0 dropped=0"
        ADAPTER.assert_spec(spec, passing, stage)
        ADAPTER.assert_spec(spec, passing.replace(spec, str(stage / spec)), stage)
        invalid = (
            "",
            passing.replace("executed=2 passed=2", "executed=0 passed=0"),
            passing.replace("passed=2", "passed=1"),
            passing + " blocked=1",
            passing + " failed=1",
            passing + " degraded=fallback",
            passing.replace("outcome=OK", "outcome=NOT_RUN"),
            passing.replace(spec, str(Path("/wrong") / spec)),
            passing + "\n" + passing,
        )
        for output in invalid:
            with self.subTest(output=output), self.assertRaises(ValueError):
                ADAPTER.assert_spec(spec, output, stage)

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
            binary.write_bytes(b"replacement")
            with self.assertRaises(ValueError):
                ADAPTER.verify_receipt(receipt, binary)

    def test_tls_rejects_missing_versioned_import_or_dependency(self):
        symbol = b"4: 0 0 FUNC GLOBAL DEFAULT UND SSL_connect@OPENSSL_3.0.0"
        dynamic = b"0 (NEEDED) [libssl.so.3]\n0 (NEEDED) [libcrypto.so.3]"
        with patch.object(ADAPTER, "run", side_effect=[
            subprocess.CompletedProcess([], 0, symbol),
            subprocess.CompletedProcess([], 0, dynamic),
        ]):
            ADAPTER.verify_tls("/usr/bin/readelf", Path("spipe"))
        for symbols, libraries in ((b"", dynamic), (symbol, b"0 (NEEDED) [libssl.so.3]")):
            with self.subTest(symbols=symbols, libraries=libraries), patch.object(
                ADAPTER, "run", side_effect=[
                    subprocess.CompletedProcess([], 0, symbols),
                    subprocess.CompletedProcess([], 0, libraries),
                ],
            ), self.assertRaises(ValueError):
                ADAPTER.verify_tls("/usr/bin/readelf", Path("spipe"))

    def test_git_source_members_must_match_the_review_revision(self):
        with tempfile.TemporaryDirectory() as folder:
            stage = Path(folder)
            member = "tracked.spl"
            content = b"val actual = 1\n"
            (stage / member).write_bytes(content)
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
                        ADAPTER.verify_git_inputs(stage, revision, stage, [member])
                    else:
                        with self.assertRaisesRegex(ValueError, "staged source differs"):
                            ADAPTER.verify_git_inputs(stage, revision, stage, [member])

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
            args = SimpleNamespace(tools=authority, snapshot=authority, readelf=authority,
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

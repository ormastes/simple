#!/usr/bin/env python3
"""Checker-only synthetic inputs; these tests never admit native artifacts."""
import importlib.util
import hashlib
import json
import struct
import subprocess
from pathlib import Path
import tempfile
import unittest
from unittest import mock
import zipfile

OWNER = Path(__file__).resolve().parents[1] / "lib/admit-ladder-seed-continuation.py"
SPEC = importlib.util.spec_from_file_location("seed_continuation", OWNER)
owner = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(owner)


class ContinuationInputs(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.plan = dict(schema="ladder-diagnostic-seed-continuation-v1", platform="linux-x86_64", threads=2,
                         origin_run=1, origin_job=2, origin_job_name="pinned failed Linux job", origin_workflow=3,
                         origin_artifact=4, origin_artifact_name="pinned immutable artifact",
                         origin_artifact_digest="sha256:" + "a" * 64, origin_source="b" * 40,
                         producer_sha256="c" * 64, expected_new_src_tree="d" * 40,
                         expected_config_blob="e" * 40,
                         changed_source_path="src/compiler/70.backend/backend/llvm_backend_tools.spl",
                         cache_scope="scope-0123456789abcdef", object_count=1)

    def write_plan(self):
        path = self.root / "plan.sdn"
        owner.record(path, self.plan)
        return path

    def fixture(self):
        seed = self.root / "producer/simple"
        seed.parent.mkdir()
        header = bytearray(64)
        header[:6] = b"\x7fELF\x02\x01"
        header[16:20] = b"\x03\x00\x3e\x00"
        seed.write_bytes(header + b"checker-only synthetic producer")
        self.plan["producer_sha256"] = owner.digest(seed)
        evidence = self.root / "evidence"
        evidence.mkdir()
        (evidence / "source-revision.txt").write_text(self.plan["origin_source"] + "\n")
        receipt = ("role: seed-native\nexit_status: 1\nplatform: linux-x86_64\n"
                   f"source_revision: {self.plan['origin_source']}\nseed_threads: 2\nadmission: none\n")
        for name in ("attempt.sdn", "seed-native-failure.sdn"):
            (evidence / name).write_text(receipt)
        (evidence / "seed-preflight.env").write_text(
            f"status=pass\nseed_sha256={self.plan['producer_sha256']}\ngit_head={self.plan['origin_source']}\n")
        scope = self.root / "cache/seed-phase1" / self.plan["cache_scope"]
        (scope / "objects").mkdir(parents=True)
        (scope / ".cache_scope").write_text("lane=default\n")
        header[16:20] = b"\x01\x00\x3e\x00"
        obj = scope / "objects/0123456789abcdef.o"
        obj.write_bytes(header + b"checker-only synthetic object")
        return seed, obj, scope

    def test_flat_plan_contract(self):
        self.assertEqual(owner.read_plan(self.write_plan()), self.plan)

    def test_reviewed_plans_match_actual_git_source_and_config_identities(self):
        repository = OWNER.parents[3]
        def git_bytes(*args):
            result = subprocess.run(["git", *args], cwd=repository, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout
        self.assertEqual(git_bytes("rev-parse", "--show-object-format").strip(), b"sha1")
        config = git_bytes("show", "HEAD:config/bootstrap.sdn")
        # Independently derive the file's Git blob identity, not its parent
        # directory tree or a hash of platform-dependent physical CRLF bytes.
        config_blob = hashlib.sha1(b"blob " + str(len(config)).encode() + b"\0" + config).hexdigest()
        self.assertEqual(config_blob, git_bytes("rev-parse", "HEAD:config/bootstrap.sdn").decode().strip())
        self.assertEqual(git_bytes("cat-file", "-t", config_blob).strip(), b"blob")
        config_tree = git_bytes("rev-parse", "HEAD:config").decode().strip()
        self.assertEqual(git_bytes("cat-file", "-t", config_tree).strip(), b"tree")
        self.assertNotEqual(config_blob, config_tree)
        source_tree = git_bytes("rev-parse", "HEAD:src").decode().strip()
        for filename in ("linux-seed-run46295275627.sdn", "windows-gnu-seed-run46295275627.sdn"):
            plan = owner.read_plan(repository / "scripts/bootstrap/diagnostic-continuation" / filename)
            self.assertEqual(plan["expected_config_blob"], config_blob, filename)
            self.assertEqual(plan["expected_new_src_tree"], source_tree, filename)
            self.assertEqual(git_bytes("rev-parse", plan["origin_source"] + ":config/bootstrap.sdn").decode().strip(), config_blob)

    def test_duplicate_plan_field_rejected(self):
        path = self.write_plan()
        with path.open("a") as stream:
            stream.write('threads: 2\n')
        with self.assertRaisesRegex(RuntimeError, "duplicate"):
            owner.read_plan(path)

    def test_missing_artifact_identity_rejected(self):
        del self.plan["origin_artifact_digest"]
        with self.assertRaisesRegex(RuntimeError, "missing or unknown"):
            owner.read_plan(self.write_plan())

    def test_msvc_plan_rejected(self):
        self.plan["platform"] = "windows-x86_64-msvc"
        with self.assertRaisesRegex(RuntimeError, "Linux"):
            owner.read_plan(self.write_plan())

    def test_windows_plan_requires_runtime_pins(self):
        self.plan["platform"] = "windows-x86_64"
        with self.assertRaisesRegex(RuntimeError, "missing or unknown"):
            owner.read_plan(self.write_plan())

    def pe_fixture(self, machine=0x8664):
        # A real bounded container shape for the existing header validator;
        # this synthetic checker fixture is never executed as a product.
        body = bytearray(1024)
        body[:2] = b"MZ"
        struct.pack_into("<I", body, 60, 128)
        body[128:132] = b"PE\0\0"
        struct.pack_into("<HH", body, 132, machine, 1)
        struct.pack_into("<HH", body, 148, 240, 0x22)
        struct.pack_into("<H", body, 152, 0x20b)
        struct.pack_into("<I", body, 168, 0x1000)
        struct.pack_into("<II", body, 208, 0x2000, 512)
        body[392:397] = b".text"
        struct.pack_into("<IIII", body, 400, 256, 0x1000, 512, 512)
        struct.pack_into("<I", body, 428, 0x60000020)
        path = self.root / "synthetic-checker.exe"
        path.write_bytes(body)
        path.chmod(0o755)
        return path

    def test_existing_strict_pe_owner_accepts_amd64_container(self):
        self.assertIsNone(owner.verify_windows_image(self.pe_fixture()))

    def test_existing_strict_pe_owner_rejects_other_machine(self):
        with self.assertRaisesRegex(RuntimeError, "operation failed"):
            owner.verify_windows_image(self.pe_fixture(0xaa64))

    def test_existing_strict_pe_owner_rejects_mz_wrapper(self):
        path = self.root / "synthetic-checker.exe"
        path.write_bytes(b"MZ" + b"source wrapper" * 8)
        path.chmod(0o755)
        with self.assertRaisesRegex(RuntimeError, "operation failed"):
            owner.verify_windows_image(path)

    def coff_fixture(self, machine=0x8664):
        directory = self.root / "synthetic-objects"
        directory.mkdir()
        body = bytearray(64)
        struct.pack_into("<HH", body, 0, machine, 1)
        (directory / "0123456789abcdef.o").write_bytes(body)
        return directory

    def test_existing_strict_coff_owner_accepts_amd64_table(self):
        self.assertIsNone(owner.verify_windows_objects(self.coff_fixture()))

    def test_existing_strict_coff_owner_rejects_other_machine(self):
        with self.assertRaisesRegex(RuntimeError, "operation failed"):
            owner.verify_windows_objects(self.coff_fixture(0xaa64))

    def declaration_fixture(self, value=0):
        header = struct.pack("<HHIIIHH", 0x8664, 0, 0, 20, 2, 0, 0)
        debug = struct.pack("<8sIhHBB", b".file", 0, -2, 0, 103, 0)
        external = struct.pack("<8sIhHBB", b"external", value, 0, 32, 2, 0)
        path = self.root / "declaration.o"
        path.write_bytes(header + debug + external + struct.pack("<I", 4))
        return path

    def test_declaration_container_is_recognized_only_for_quarantine(self):
        self.assertIsNone(owner.inspect_declaration_container(self.declaration_fixture()))

    def test_declaration_common_definition_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "definitions/common"):
            owner.inspect_declaration_container(self.declaration_fixture(value=8))

    def test_declaration_symbol_bounds_rejected(self):
        path = self.declaration_fixture()
        body = bytearray(path.read_bytes())
        struct.pack_into("<I", body, 12, 100)
        path.write_bytes(body)
        with self.assertRaisesRegex(RuntimeError, "symbol table outside"):
            owner.inspect_declaration_container(path)

    def test_declaration_long_name_bounds_rejected(self):
        path = self.declaration_fixture()
        body = bytearray(path.read_bytes())
        body[38:46] = b"\0\0\0\0" + struct.pack("<I", 200)
        path.write_bytes(body)
        with self.assertRaisesRegex(RuntimeError, "name outside"):
            owner.inspect_declaration_container(path)

    def test_private_cache_copy_quarantines_declarations_preserves_originals_and_keys(self):
        cache = self.root / "original-cache"
        scope = cache / "scope-0123456789abcdef"
        objects = scope / "objects"
        objects.mkdir(parents=True)
        (scope / ".cache_scope").write_bytes(b"lane=default\n")
        code = objects / "1111111111111111.o"
        code.write_bytes(b"checker-only reusable input")
        declaration = objects / "2222222222222222.o"
        declaration.write_bytes(self.declaration_fixture().read_bytes())
        rows = [(code.relative_to(cache).as_posix(), code.stat().st_size, owner.digest(code), "reusable-native-object-input"),
                (declaration.relative_to(cache).as_posix(), declaration.stat().st_size, owner.digest(declaration), "unsupported-declaration-container")]
        destination = self.root / "private-cache"
        self.assertEqual(owner.copy_reusable_cache(cache, destination, rows), (1, 1))
        self.assertEqual((destination / code.relative_to(cache)).read_bytes(), code.read_bytes())
        self.assertFalse((destination / declaration.relative_to(cache)).exists())
        self.assertTrue(declaration.is_file())
        self.assertEqual(owner.digest(declaration), rows[1][2])
        self.assertEqual((destination / "scope-0123456789abcdef/.cache_scope").read_bytes(), b"lane=default\n")

    def test_cache_selection_keeps_strict_code_owner_and_marks_only_declarations(self):
        seed, obj, scope = self.fixture()
        seed.rename(seed.with_suffix(".exe"))
        self.plan.update(platform="windows-x86_64", object_count=2)
        for name in ("attempt.sdn", "seed-native-failure.sdn"):
            path = self.root / "evidence" / name
            path.write_text(path.read_text().replace("linux-x86_64", "windows-x86_64"))
        code = bytearray(64)
        struct.pack_into("<HH", code, 0, 0x8664, 1)
        obj.write_bytes(code)
        declaration = scope / "objects/fedcba9876543210.o"
        declaration.write_bytes(self.declaration_fixture().read_bytes())
        # Checker-only role wiring: unchanged native validators have separate
        # real-artifact proof and are not re-executed as product acceptance.
        with mock.patch.object(owner, "verify_windows_image"), mock.patch.object(owner, "verify_windows_objects") as strict:
            _, _, rows = owner.inspect_artifact(self.root, self.plan)
        strict.assert_called_once_with(scope / "objects", [declaration.name])
        roles = {Path(path).name: role for path, _, _, role in rows}
        self.assertEqual(roles[obj.name], "reusable-native-object-input")
        self.assertEqual(roles[declaration.name], "unsupported-declaration-container")

    def test_actual_zip_digest_required_before_extract(self):
        archive = self.root / "artifact.zip"
        with zipfile.ZipFile(archive, "w") as bundle:
            bundle.writestr("producer/simple", b"synthetic checker input")
        with self.assertRaisesRegex(RuntimeError, "actual artifact ZIP digest"):
            owner.extract_verified_zip(archive, self.root / "extracted", "sha256:" + "0" * 64)
        self.assertFalse((self.root / "extracted").exists())

    def test_exact_zip_payload_extracts(self):
        archive = self.root / "artifact.zip"
        with zipfile.ZipFile(archive, "w") as bundle:
            bundle.writestr("producer/simple", b"synthetic checker input")
        destination = self.root / "extracted"
        owner.extract_verified_zip(archive, destination, "sha256:" + owner.digest(archive))
        self.assertEqual((destination / "producer/simple").read_bytes(), b"synthetic checker input")

    def test_matching_zip_digest_does_not_allow_escape(self):
        archive = self.root / "artifact.zip"
        with zipfile.ZipFile(archive, "w") as bundle:
            bundle.writestr("../escaped", b"synthetic checker input")
        with self.assertRaisesRegex(RuntimeError, "unsafe artifact"):
            owner.extract_verified_zip(archive, self.root / "extracted", "sha256:" + owner.digest(archive))

    def test_destination_dotdot_escape_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "escapes workspace"):
            owner.private_destination(self.root / ".." / "escaped", self.root)

    def test_ignored_declared_alias_allowed(self):
        catalog = "kind\tpath\torigin\tsha256\nfile\tsrc/lib/alias.spl\tsrc/app/target.spl\t" + "a" * 64 + "\n"
        self.assertIsNone(owner.validate_ignored_sources(catalog, ["src/lib/alias.spl"]))

    def test_ignored_undeclared_source_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "undeclared ignored"):
            owner.validate_ignored_sources("kind\tpath\torigin\tsha256\n", ["src/lib/hidden.spl"])

    def test_linux_ignored_source_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "ignored physical SPL"):
            owner.check_linux_sources("", "src/lib/hidden.spl")

    def test_outside_source_spl_delta_rejected(self):
        def changed(*args):
            self.assertIn(":(glob)**/*.spl", args)
            return "examples/alias-origin.spl\n" + self.plan["changed_source_path"]
        with self.assertRaisesRegex(RuntimeError, "outside-source SPL"):
            owner.check_source_delta(changed, self.plan["origin_source"], self.plan["changed_source_path"])

    def test_ambient_runtime_override_rejected(self):
        with mock.patch.dict(owner.os.environ, {"SIMPLE_RUNTIME_PATH": "unowned-runtime"}):
            with self.assertRaisesRegex(RuntimeError, "ambient SIMPLE_RUNTIME_PATH"):
                owner.check_ambient_runtime()

    def materialized_checkout(self):
        workspace = self.root / "source checkout"
        workspace.mkdir()
        repository = OWNER.parents[3]
        for relative in ("scripts/bootstrap/product-overlay.pl", "scripts/bootstrap/lib/BootstrapProductOverlay.pm",
                         "scripts/bootstrap/collect-windows-phase2-objects.py"):
            result = subprocess.run(["git", "show", "HEAD:" + relative], cwd=repository, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            path = workspace / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(result.stdout)
        (workspace / "src/app").mkdir(parents=True)
        body = b'fn main():\n    print "checker-only source fixture"\n'
        (workspace / "src/app/main.spl").write_bytes(body)
        (workspace / "src/lib").mkdir()
        alias = workspace / "src/lib/alias.spl"
        alias.write_bytes(b"../app/main.spl")
        (workspace / ".gitignore").write_text("__pycache__/\nsrc/lib/hidden.spl\n")
        def git_read(*args, payload=None):
            result = subprocess.run(["git", *args], cwd=workspace, input=payload, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout.decode().strip()
        git_read("init", "-q")
        git_read("config", "core.symlinks", "false")
        git_read("add", "--", ".")
        link_blob = git_read("hash-object", "-w", "--stdin", payload=b"../app/main.spl")
        git_read("update-index", "--add", "--cacheinfo", "120000," + link_blob + ",src/lib/alias.spl")
        git_read("-c", "user.name=Checker fixture", "-c", "user.email=checker@example.invalid", "commit", "-qm", "source guard fixture")
        alias.write_bytes(body)
        revision = git_read("rev-parse", "HEAD")
        receipt = workspace / "receipt.sdn"
        # Synthetic checker receipt, never a product/source admission claim.
        # Keep it ignored like the actual build/ladder evidence directory.
        with (workspace / ".git/info/exclude").open("a") as stream:
            stream.write("\n/receipt.sdn\n")
        receipt.write_text(f"root={workspace.as_posix()}\nhead={revision}\nresult=complete\nfailed=0\nrecord_count=0\nrecords_begin\nrecords_end\n")
        return workspace, receipt, revision, git_read

    def test_real_materialized_alias_owner_transports_checkout_with_spaces(self):
        workspace, receipt, revision, git_read = self.materialized_checkout()
        self.assertEqual(owner.materialized_source_binding(workspace, receipt, revision, git_read), owner.digest(receipt))

    def test_real_alias_owner_rejects_ignored_unowned_source(self):
        workspace, receipt, revision, git_read = self.materialized_checkout()
        (workspace / "src/lib/hidden.spl").write_text("fn hidden():\n    0\n")
        with self.assertRaisesRegex(RuntimeError, "undeclared ignored"):
            owner.materialized_source_binding(workspace, receipt, revision, git_read)

    def test_early_command_failure_retains_bounded_original_stream_identities(self):
        logs = self.root / "commands"
        logs.mkdir()
        stdout = b"original controller stdout" * 500
        stderr = b"original controller stderr" * 500
        result = subprocess.CompletedProcess(["perl", "fixture"], 2, stdout, stderr)
        with mock.patch.object(owner, "COMMAND_LOG_ROOT", logs), mock.patch.object(owner, "COMMAND_INDEX", 0), \
                mock.patch.object(owner.subprocess, "run", return_value=result):
            with self.assertRaisesRegex(RuntimeError, "operation failed with exit 2"):
                owner.run(["perl", "fixture"], self.root)
        fields = {key: json.loads(value) for key, value in
                  (line.split(": ", 1) for line in (logs / "001.sdn").read_text().splitlines())}
        self.assertEqual(fields["stdout_bytes"], len(stdout))
        self.assertEqual(fields["stderr_bytes"], len(stderr))
        self.assertEqual(fields["stdout_sha256"], hashlib.sha256(stdout).hexdigest())
        self.assertEqual(fields["stderr_sha256"], hashlib.sha256(stderr).hexdigest())
        self.assertEqual(fields["stderr_head_hex"], stderr[:2048].hex())
        self.assertEqual(fields["stderr_tail_hex"], stderr[-2048:].hex())
        self.assertEqual(fields["cwd"], str(self.root))

    def runtime_fixture(self):
        runtime = self.root / "producer/runtime"
        runtime.mkdir(parents=True)
        workspace = self.root / "checkout"
        cargo = workspace / "src/compiler_rust/Cargo.toml"
        cargo.parent.mkdir(parents=True)
        cargo.write_bytes(b"checker-only Cargo input")
        (runtime / "cargo-inputs").mkdir()
        (runtime / "cargo-inputs/Cargo.toml").write_bytes(cargo.read_bytes())
        archive = runtime / "libsimple_native_all.a"
        archive.write_bytes(b"!<arch>\nchecker-only archive input")
        toolchain = runtime / "toolchain.txt"
        toolchain.write_bytes(b"checker-only tool identity")
        receipt = runtime / "retention.sdn"
        fields = dict(schema="phase-ladder-cargo-runtime-retention-v1", status="complete", retention_complete="true",
                      source_revision=self.plan["origin_source"], producer_sha256=self.plan["producer_sha256"],
                      environment_SIMPLE_WINDOWS_ABI="gnu", file_count="2", file_0_relative="libsimple_native_all.a",
                      file_0_sha256=owner.digest(archive), file_1_relative="cargo-inputs/Cargo.toml",
                      file_1_sha256=owner.digest(cargo))
        # Match the canonical owner's bare true/count fields, quoted identities.
        owner.record(receipt, fields)
        text = receipt.read_text().replace('retention_complete: "true"', 'retention_complete: true')
        receipt.write_text(text)
        self.plan.update(platform="windows-x86_64", runtime_archive_sha256=owner.digest(archive),
                         runtime_retention_sha256=owner.digest(receipt), runtime_toolchain_sha256=owner.digest(toolchain))
        return workspace, archive, receipt

    def test_windows_runtime_exact_pins(self):
        workspace, _, _ = self.runtime_fixture()
        _, files = owner.inspect_windows_runtime(self.root, self.plan, workspace)
        self.assertEqual(len(files), 2)

    def test_windows_runtime_changed_bytes_rejected(self):
        workspace, archive, _ = self.runtime_fixture()
        archive.write_bytes(archive.read_bytes() + b"changed")
        with self.assertRaisesRegex(RuntimeError, "runtime file identity"):
            owner.inspect_windows_runtime(self.root, self.plan, workspace)

    def test_windows_runtime_changed_cargo_input_rejected(self):
        workspace, _, _ = self.runtime_fixture()
        (workspace / "src/compiler_rust/Cargo.toml").write_bytes(b"changed")
        with self.assertRaisesRegex(RuntimeError, "Cargo input differs"):
            owner.inspect_windows_runtime(self.root, self.plan, workspace)

    def test_windows_runtime_retention_change_rejected(self):
        workspace, _, receipt = self.runtime_fixture()
        receipt.write_bytes(receipt.read_bytes() + b"changed")
        with self.assertRaisesRegex(RuntimeError, "retention record"):
            owner.inspect_windows_runtime(self.root, self.plan, workspace)

    def test_synthetic_artifact_inventory(self):
        seed, obj, _ = self.fixture()
        actual_seed, _, rows = owner.inspect_artifact(self.root, self.plan)
        self.assertEqual(actual_seed, seed)
        self.assertEqual(rows[0][2], owner.digest(obj))
        self.assertEqual(len(rows), 1)

    def test_seed_byte_change_rejected(self):
        seed, _, _ = self.fixture()
        seed.write_bytes(seed.read_bytes() + b"changed")
        with self.assertRaisesRegex(RuntimeError, "seed identity"):
            owner.inspect_artifact(self.root, self.plan)

    def test_non_elf_producer_rejected_even_with_matching_hash(self):
        seed, _, _ = self.fixture()
        seed.write_bytes(b"source wrapper")
        self.plan["producer_sha256"] = owner.digest(seed)
        with self.assertRaisesRegex(RuntimeError, "ELF"):
            owner.inspect_artifact(self.root, self.plan)

    def test_non_object_elf_rejected(self):
        _, obj, _ = self.fixture()
        obj.write_bytes(b"\x7fELF\x02\x01" + bytes(58))
        with self.assertRaisesRegex(RuntimeError, "cached ELF"):
            owner.inspect_artifact(self.root, self.plan)

    def test_foreign_cache_lane_rejected(self):
        _, _, scope = self.fixture()
        (scope / ".cache_scope").write_text("lane=foreign\n")
        with self.assertRaisesRegex(RuntimeError, "lane mismatch"):
            owner.inspect_artifact(self.root, self.plan)

    def test_origin_source_mismatch_rejected(self):
        self.fixture()
        (self.root / "evidence/source-revision.txt").write_text("f" * 40)
        with self.assertRaisesRegex(RuntimeError, "source mismatch"):
            owner.inspect_artifact(self.root, self.plan)

    def origin(self):
        return (dict(id=1, head_sha=self.plan["origin_source"], workflow_id=3, status="in_progress"),
                dict(id=2, run_id=1, name=self.plan["origin_job_name"], status="completed", conclusion="failure"),
                dict(id=4, name=self.plan["origin_artifact_name"], expired=False,
                     workflow_run=dict(id=1, head_sha=self.plan["origin_source"]),
                     digest=self.plan["origin_artifact_digest"]))

    def test_failed_job_allowed_while_independent_sibling_run_live(self):
        self.assertIsNone(owner.verify_origin(self.plan, *self.origin()))

    def test_live_job_rejected(self):
        origin, job, artifact = self.origin()
        job["status"] = "in_progress"
        with self.assertRaisesRegex(RuntimeError, "pinned failed job"):
            owner.verify_origin(self.plan, origin, job, artifact)

    def test_other_artifact_bytes_rejected(self):
        origin, job, artifact = self.origin()
        artifact["digest"] = "sha256:" + "0" * 64
        with self.assertRaisesRegex(RuntimeError, "artifact mismatch"):
            owner.verify_origin(self.plan, origin, job, artifact)


if __name__ == "__main__":
    unittest.main()

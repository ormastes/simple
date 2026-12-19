"""Trusted-runner fixtures: real BASE permission/seal/banner/syntax owners, no compiler."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
MANIFEST = "config/check/bootstrap_protected_scripts.sdn"
STEM = "config/check/bootstrap_protected_scripts"
SEAL_ANCHOR = ("seal-of " + MANIFEST + "\n").encode("ascii")
SCRIPT = "scripts/bootstrap/bootstrap-from-scratch.sh"
BASH = shutil.which("bash")


class TrustedProtectedOverlayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not sys.platform.startswith("linux"):
            raise unittest.SkipTest("BLOCKED: full trusted BASE worktree fixtures require supported Linux CI; "
                                    "Windows Git 2.56 worktree-add timeout is retained separately")

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="trusted protected overlay ")
        self.addCleanup(self.temporary.cleanup)
        self.repo = Path(self.temporary.name) / "candidate"
        self.repo.mkdir()
        self.env = dict(os.environ)
        for key in ("PR_LABELS", "ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT", "BASH_ENV", "ENV", "GIT_DIR",
                    "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_CONFIG_COUNT", "GIT_CONFIG_PARAMETERS"):
            self.env.pop(key, None)
        if os.name == "nt":
            self.env["PATH"] = "C:/Program Files/Git/usr/bin;C:/Program Files/Git/mingw64/bin;" + self.env["PATH"]
        self.git("init", "-q")
        self.git("config", "user.name", "Protected overlay fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.git("config", "core.autocrlf", "false")
        self.git("config", "core.symlinks", "false" if os.name == "nt" else "true")
        self.write(".gitattributes", b"*.bat text eol=crlf\n*.cmd text eol=crlf\n*.sh text eol=lf\n*.shs text eol=lf\n")
        for path in ("scripts/check/run-trusted-base-gate.shs", "scripts/check/check-protected-bootstrap-user-permission.shs",
                     "scripts/check/fast-verify-bootstrap-scripts.shs", "scripts/check/sdn-seal-lib.shs"):
            self.write(path, (ROOT / path).read_bytes())
        source = (ROOT / MANIFEST).read_text()
        self.paths = re.findall(r"^    ([^,]+), (sh|bat), [0-9a-f]{64}, (sh|bash|bat)$", source, re.M)
        self.assertTrue(self.paths)
        for path, banner, shell in self.paths:
            body = (b"@echo off\nREM PROTECTED BOOTSTRAP SCRIPT - DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER\nexit /b 0\n"
                    if banner == "bat" else
                    b"#!/bin/sh\n# PROTECTED BOOTSTRAP SCRIPT - DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER\nexit 0\n")
            self.write(path, body)
        self.write(MANIFEST, source.encode())
        self.write("config/check/sdn_seal_policy.sdn", (ROOT / "config/check/sdn_seal_policy.sdn").read_bytes())
        self.write("config/check/must_check_gates.sdn", b"BASE-GATE-LIST\n")
        self.write("scripts/check/private_import_baseline.txt", b"fixture baseline\n")
        # The fixture's BASE dispatcher is deliberately small. Its real BASE
        # verifier still executes seal/hash/banner/syntax and this BASE path row.
        self.write("scripts/check/check-bootstrap-path-matrix-all.shs", b"#!/bin/sh\n[ \"$1\" = --fast ] || exit 2\necho BASE_PATH_OWNER\n")
        self.write("scripts/check/run-gate-tier.shs", b'''#!/bin/sh
set -eu
[ "$(cat "$RUN_GATE_TIER_ROOT/config/check/must_check_gates.sdn")" = BASE-GATE-LIST ]
[ ! -e "$RUN_GATE_TIER_ROOT/config/check/candidate_approval.sdn" ]
case " $* " in *" --manifest-rev $PRIVATE_IMPORT_BASE "*) ;; *) exit 2 ;; esac
sh "$RUN_GATE_TIER_ROOT/scripts/check/fast-verify-bootstrap-scripts.shs" --root "$RUN_GATE_TIER_ROOT"
echo BASE_DISPATCH_COMPLETED
''')
        self.reseal()
        self.base = self.commit("fixture BASE")
        self.launcher = Path(self.temporary.name) / "BASE-launcher.shs"
        self.launcher.write_bytes(self.git("show", self.base + ":scripts/check/run-trusted-base-gate.shs"))

    def git(self, *args, input=None):
        return subprocess.run(["git", "-C", str(self.repo), *args], input=input, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, check=True, env=self.env).stdout

    def write(self, relative, data):
        path = self.repo / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-qm", message)
        return self.git("rev-parse", "HEAD").decode().strip()

    def seal(self, body=SEAL_ANCHOR):
        for path in (self.repo / "config/check").glob("bootstrap_protected_scripts.*.csm"):
            path.unlink()
        tool = shutil.which("xxhsum")
        self.assertIsNotNone(tool, "real native xxhsum is required; no stand-in or Simple seed")
        raw = (self.repo / MANIFEST).read_bytes().replace(b"\r", b"")
        result = subprocess.run([tool, "-H3"], input=raw, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
        digest = re.search(rb"(?<![0-9a-f])[0-9a-f]{16}(?![0-9a-f])", result.stdout)
        self.assertIsNotNone(digest, result.stdout)
        self.write(STEM + ".xxh3_" + digest.group().decode() + ".csm", body)

    def reseal(self):
        path = self.repo / MANIFEST
        source = path.read_text()
        for relative, banner, shell in self.paths:
            digest = hashlib.sha256((self.repo / relative).read_bytes().replace(b"\r", b"")).hexdigest()
            source = re.sub(r"(^    " + re.escape(relative) + r", " + banner + r", )[0-9a-f]{64}(, " + shell + r"$)",
                            lambda match: match[1] + digest + match[2], source, flags=re.M)
        path.write_text(source, encoding="utf-8", newline="\n")
        self.seal()

    def candidate(self):
        self.write(SCRIPT, (self.repo / SCRIPT).read_bytes() + b"# authorized candidate body\n")
        self.reseal()

    def run_gate(self, authorized=False, ref=None):
        env = dict(self.env)
        if authorized:
            # This is the existing workflow-authenticated mechanism. Candidate
            # files/approval switches are never used as authority.
            env["PR_LABELS"] = "allow-protected-bootstrap-change"
        head = ref or self.git("rev-parse", "HEAD").decode().strip()
        result = subprocess.run([BASH, "--noprofile", "--norc", self.launcher.as_posix(),
            "--repo", self.repo.as_posix(), "--base", self.base, "--ref", head, "--jobs", "1"],
            env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=45)
        return result.returncode, result.stdout.decode("utf-8", errors="replace")

    def rejected(self, authorized=True):
        code, output = self.run_gate(authorized)
        self.assertNotEqual(code, 0, output)
        self.assertNotIn("BASE_DISPATCH_COMPLETED", output)
        return output

    def test_authorized_coherent_reseal_uses_BASE_permission_and_verifier(self):
        self.candidate()
        self.commit("authorized reseal")
        code, output = self.run_gate(True)
        self.assertEqual(code, 0, output)
        self.assertIn("authorized (label:allow-protected-bootstrap-change)", output)
        self.assertIn("BASE_DISPATCH_COMPLETED", output)

    def test_unchanged_data_needs_no_permission(self):
        self.write("unrelated.txt", b"ordinary PR\n")
        self.commit("unrelated")
        code, output = self.run_gate()
        self.assertEqual(code, 0, output)
        self.assertIn("BASE_DISPATCH_COMPLETED", output)

    def test_changed_data_without_permission_is_rejected(self):
        self.candidate()
        self.commit("unauthorized reseal")
        self.assertIn("USER-PERMISSION-REQUIRED", self.rejected(False))

    def test_candidate_checker_policy_and_gate_list_cannot_replace_BASE(self):
        self.candidate()
        self.write("scripts/check/check-protected-bootstrap-user-permission.shs", b"exit 0\n")
        self.write("scripts/check/fast-verify-bootstrap-scripts.shs", b"exit 0\n")
        self.write("scripts/check/run-gate-tier.shs", b"echo CANDIDATE_DISPATCH\n")
        self.write("scripts/check/run-trusted-base-gate.shs", b"echo CANDIDATE_LAUNCHER\nexit 0\n")
        self.write("config/check/sdn_seal_policy.sdn", b"seal_policy |glob, algo|\n    *, crc32\n")
        self.write("config/check/must_check_gates.sdn", b"CANDIDATE-GATE-LIST\n")
        self.write("config/check/candidate_approval.sdn", b"allow: true\n")
        self.commit("candidate policy attack")
        code, output = self.run_gate(True)
        self.assertEqual(code, 0, output)
        self.assertIn("BASE_DISPATCH_COMPLETED", output)
        self.assertNotIn("CANDIDATE_DISPATCH", output)

    def test_candidate_approval_data_and_checker_do_not_authorize(self):
        self.candidate()
        self.write("scripts/check/check-protected-bootstrap-user-permission.shs", b"exit 0\n")
        self.write("config/check/candidate_approval.sdn", b"allow: true\n")
        self.commit("candidate approval attack")
        self.assertIn("USER-PERMISSION-REQUIRED", self.rejected(False))

    def test_removed_duplicate_extra_or_weakened_rows_fail_closed(self):
        original = (self.repo / MANIFEST).read_text()
        row = next(line for line in original.splitlines(True) if line.startswith("    "))
        for variant in (original.replace(row, "", 1), original + row,
                        original + "    scripts/bootstrap/extra.sh, sh, " + "0" * 64 + ", sh\n",
                        original.replace(", bash\n", ", sh\n", 1)):
            with self.subTest(variant=variant[-100:]):
                self.write(MANIFEST, variant.encode())
                self.seal()
                self.commit("invalid inventory")
                self.rejected()

    def test_missing_stale_multiple_and_nonempty_seals_fail_closed(self):
        self.candidate()
        self.commit("candidate")
        seal = next((self.repo / "config/check").glob("bootstrap_protected_scripts.*.csm"))
        seal.write_bytes(b"not empty")
        self.commit("nonempty seal")
        self.rejected()
        seal.unlink()
        self.commit("missing seal")
        self.rejected()
        self.write(STEM + ".xxh3_0000000000000000.csm", b"")
        self.commit("stale seal")
        self.rejected()
        self.seal()
        self.write(STEM + ".xxh3_0000000000000000.csm", b"")
        self.commit("multiple seals")
        self.rejected()

    def test_legacy_empty_seal_accepted_and_wrong_anchor_rejected(self):
        self.candidate()
        self.seal(b"")
        self.commit("legacy empty seal")
        code, output = self.run_gate(True)
        self.assertEqual(code, 0, output)
        self.assertIn("BASE_DISPATCH_COMPLETED", output)
        seal = next((self.repo / "config/check").glob("bootstrap_protected_scripts.*.csm"))
        seal.write_bytes(b"seal-of config/check/other.sdn\n")
        self.commit("wrong anchor seal")
        self.rejected()

    def test_malformed_manifest_and_candidate_approval_field_are_rejected(self):
        original = (self.repo / MANIFEST).read_text()
        for variant in (original.replace("|path, banner_kind, sha256, syntax_shell|", "|path, banner_kind, sha256|"),
                        original + "allow_protected_bootstrap_edit: true\n",
                        original.replace("    scripts/bootstrap/", "    ../scripts/bootstrap/", 1)):
            with self.subTest(variant=variant[-100:]):
                self.write(MANIFEST, variant.encode())
                self.seal()
                self.commit("malformed manifest")
                self.rejected()

    def test_missing_manifest_is_rejected(self):
        (self.repo / MANIFEST).unlink()
        self.commit("missing manifest")
        self.assertIn("unique stage-0", self.rejected())

    def test_candidate_cannot_weaken_BASE_seal_algorithm(self):
        self.candidate()
        for seal in (self.repo / "config/check").glob("bootstrap_protected_scripts.*.csm"):
            seal.unlink()
        self.write(STEM + ".crc32_00000000.csm", b"")
        self.write("config/check/sdn_seal_policy.sdn", b"seal_policy |glob, algo|\n    *, crc32\n")
        self.commit("weaken seal algorithm")
        self.assertIn("sdn-seal", self.rejected())

    def test_unmerged_index_stages_are_rejected(self):
        self.candidate()
        self.commit("candidate")
        oid = self.git("rev-parse", "HEAD:" + MANIFEST).decode().strip()
        records = "0 " + "0" * 40 + "\t" + MANIFEST + "\n"
        records += "100644 " + oid + " 2\t" + MANIFEST + "\n100644 " + oid + " 3\t" + MANIFEST + "\n"
        self.git("update-index", "--index-info", input=records.encode())
        self.rejected()

    def test_candidate_PYTHONPATH_and_import_module_are_not_executed(self):
        self.candidate()
        self.write("subprocess.py", b"raise RuntimeError('candidate import executed')\n")
        self.commit("candidate import attack")
        self.env["PYTHONPATH"] = str(self.repo)
        code, output = self.run_gate(True)
        self.assertEqual(code, 0, output)
        self.assertNotIn("candidate import executed", output)

    def test_BASE_known_text_CRLF_checkout_is_accepted_but_byte_tamper_is_not(self):
        self.candidate()
        self.commit("candidate")
        wrapper = next(path for path, _, shell in self.paths if shell == "bat")
        path = self.repo / wrapper
        path.write_bytes(path.read_bytes().replace(b"\r", b"").replace(b"\n", b"\r\n"))
        code, output = self.run_gate(True)
        self.assertEqual(code, 0, output)
        path.write_bytes(path.read_bytes().replace(b"exit /b 0", b"exit /b 1"))
        self.assertIn("worktree differs", self.rejected())

    def test_oversized_candidate_manifest_is_rejected_before_loading(self):
        self.write(MANIFEST, (self.repo / MANIFEST).read_bytes() + b"#" * 16384)
        self.seal()
        self.commit("oversized manifest")
        self.assertIn("byte bound", self.rejected())

    def test_linked_stage_mode_is_rejected(self):
        self.candidate()
        self.commit("candidate")
        seal = next((self.repo / "config/check").glob("bootstrap_protected_scripts.*.csm"))
        relative = seal.relative_to(self.repo).as_posix()
        oid = self.git("hash-object", "-w", "--stdin", input=b"outside").decode().strip()
        self.git("update-index", "--cacheinfo", "120000," + oid + "," + relative)
        self.git("commit", "-qm", "linked seal")
        self.rejected()

    def test_index_and_worktree_tamper_are_rejected(self):
        self.candidate()
        self.commit("candidate")
        path = self.repo / MANIFEST
        path.write_bytes(path.read_bytes() + b"# worktree tamper\n")
        self.assertIn("worktree differs", self.rejected())
        self.git("add", MANIFEST)
        self.assertIn("index differs", self.rejected())

    def test_untracked_extra_seal_is_rejected(self):
        self.candidate()
        self.commit("candidate")
        self.write(STEM + ".xxh3_0000000000000000.csm", b"")
        self.assertIn("physical namespace", self.rejected())

    def test_changed_script_without_matching_digest_is_rejected(self):
        self.write(SCRIPT, (self.repo / SCRIPT).read_bytes() + b"# unsealed script body\n")
        self.commit("script mismatch")
        self.assertIn("sha256", self.rejected())

    def test_changed_data_cannot_use_unrelated_permission_ref(self):
        self.candidate()
        self.commit("candidate")
        code, output = self.run_gate(True, self.base)
        self.assertNotEqual(code, 0, output)
        self.assertNotIn("BASE_DISPATCH_COMPLETED", output)

    def test_physical_alias_parent_is_rejected(self):
        self.candidate()
        self.commit("candidate")
        parent = self.repo / "config/check"
        target = self.repo / "physical-check"
        self.assertTrue(parent.is_relative_to(self.repo) and target.is_relative_to(self.repo))
        parent.rename(target)
        if os.name == "nt":
            subprocess.run(["cmd.exe", "/c", "mklink", "/J", str(parent), str(target)], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        else:
            parent.symlink_to(target, target_is_directory=True)
        self.assertIn("linked/reparse", self.rejected())


if __name__ == "__main__":
    unittest.main()

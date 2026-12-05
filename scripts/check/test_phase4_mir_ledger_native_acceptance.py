"""Checker invariants only; filesystem fixtures never qualify a native owner."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from contextlib import redirect_stdout
from io import StringIO
from types import SimpleNamespace
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "ledger_acceptance", Path(__file__).with_name("phase4-mir-ledger-native-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)


class LedgerCheckerTests(unittest.TestCase):
    def workspace_temp(self):
        # Match real checker queues. Hosted Windows keeps TEMP on C: while
        # the checkout may be on D:, where cross-drive relpath is undefined.
        parent = acceptance.WORKSPACE / "build"
        parent.mkdir(parents=True, exist_ok=True)
        return tempfile.TemporaryDirectory(prefix="ledger-checker-", dir=parent)

    def test_observation_requires_integer_code_and_distinct_fields(self):
        good = 'schema: mir-ledger-native-observation-v1\nclaim_code: -3\npid: 123\n'
        self.assertEqual(acceptance.parse_observation(good)["claim_code"], -3)
        with self.assertRaisesRegex(AssertionError, "actual claim code"):
            acceptance.parse_observation(good.replace("-3", "true"))
        with self.assertRaisesRegex(AssertionError, "duplicate"):
            acceptance.parse_observation(good + "pid: 456\n")

    def admission_transition(self, directory):
        root = Path(directory) / "cache" / "hir" / "mir-queue"
        child = Path(directory) / "other-cwd"
        admitted = {"case": "admit", "applied": True, "restored": True, "pid": 101,
                    "root": str(root), "argument_root": str(root), "cwd": str(acceptance.WORKSPACE)}
        claimed = {"case": "claim", "pid": 102, "root": str(root), "cwd": str(child), "claim_code": 1}
        return admitted, claimed, root, child

    def test_admission_requires_absolute_native_root_and_distinct_cwd_process(self):
        with self.workspace_temp() as directory:
            acceptance.verify_admission_transition(*self.admission_transition(directory))

    def test_admission_rejects_same_process(self):
        with self.workspace_temp() as directory:
            admitted, claimed, root, child = self.admission_transition(directory)
            claimed["pid"] = admitted["pid"]
            with self.assertRaisesRegex(AssertionError, "process boundary"):
                acceptance.verify_admission_transition(admitted, claimed, root, child)

    def test_admission_rejects_unchanged_child_cwd(self):
        with self.workspace_temp() as directory:
            admitted, claimed, root, child = self.admission_transition(directory)
            claimed["cwd"] = str(acceptance.WORKSPACE)
            with self.assertRaisesRegex(AssertionError, "distinct child cwd"):
                acceptance.verify_admission_transition(admitted, claimed, root, child)

    def test_admission_rejects_relative_or_changed_root(self):
        with self.workspace_temp() as directory:
            admitted, claimed, root, child = self.admission_transition(directory)
            admitted["argument_root"] = "build/relative"
            with self.assertRaisesRegex(AssertionError, "admitted absolutely"):
                acceptance.verify_admission_transition(admitted, claimed, root, child)
            admitted["argument_root"] = str(root)
            claimed["root"] = str(root / "different")
            with self.assertRaisesRegex(AssertionError, "immutable handoff"):
                acceptance.verify_admission_transition(admitted, claimed, root, child)

    def test_admission_rejects_failed_environment_restore(self):
        with self.workspace_temp() as directory:
            admitted, claimed, root, child = self.admission_transition(directory)
            admitted["restored"] = False
            with self.assertRaisesRegex(AssertionError, "exactly restore"):
                acceptance.verify_admission_transition(admitted, claimed, root, child)

    def test_admission_rejects_publication_failure_and_boolean_claim_code(self):
        with self.workspace_temp() as directory:
            admitted, claimed, root, child = self.admission_transition(directory)
            for code in (-3, 0, True):
                claimed["claim_code"] = code
                with self.assertRaisesRegex(AssertionError, "fresh module"):
                    acceptance.verify_admission_transition(admitted, claimed, root, child)

    def test_unadmitted_native_root_never_reaches_claim_child(self):
        # Checker control-flow fixture only: this does not execute or qualify
        # an artifact, and explicitly replaces native identity and execution.
        commands = []

        class FixtureEvidence:
            def __init__(self, directory, timeout):
                pass

            def run(self, name, command, **kwargs):
                commands.append(name)
                observation = {"schema": "native-build-cache-admission-observation-v1", "case": "admit",
                               "applied": True, "restored": True, "pid": 101, "root": "unadmitted-relative",
                               "argument_root": "unadmitted-relative", "cwd": str(acceptance.WORKSPACE)}
                return 0, "\n".join(acceptance.sdn_lines(observation))

        with self.workspace_temp() as directory:
            binary = Path(directory) / "checker-only-fixture"
            binary.write_bytes(b"checker fixture; not native acceptance")
            args = SimpleNamespace(binary=binary, evidence=Path(directory) / "receipt.sdn", timeout=1)
            with patch.object(acceptance.tools, "native_identity", return_value=(binary, acceptance.tools.digest(binary))), \
                    patch.object(acceptance.tools, "Evidence", FixtureEvidence), redirect_stdout(StringIO()):
                self.assertEqual(acceptance.run_cache_admission(args), 1)
            self.assertEqual(commands, ["plain-admit", "fork-admit"])
            self.assertIn('status: "FAIL"', args.evidence.read_text())

    def test_relative_failure_is_classified_without_calling_it_a_pass(self):
        cases = [{"name": name, "observation": {"claim_code": code}} for name, code in
                 (("relplain", 1), ("relfork0", -3), ("absplain", 1), ("absfork0", 1))]
        self.assertEqual(acceptance.hypothesis(cases),
                         "confirmed-relative-publication-failure-with-absolute-success")
        cases[-1]["observation"]["claim_code"] = -3
        self.assertEqual(acceptance.hypothesis(cases), "inconclusive")

    def test_successful_relative_and_absolute_claims_disprove_at_tested_depth(self):
        cases = [{"name": name, "observation": {"claim_code": 1}} for name in
                 ("relplain", "relfork0", "absplain", "absfork0")]
        self.assertEqual(acceptance.hypothesis(cases), "disproved-at-tested-path-depth")

    def fixture(self, root):
        self.assertEqual(root.parent, acceptance.WORKSPACE / "build")
        self.assertEqual(root.drive.casefold(), acceptance.WORKSPACE.drive.casefold())
        module, key = "lib.common.encoding.external_text.cas", "a" * 64
        owners = ("cas-parent+fork-a", "cas-parent+fork-b")
        cases = [{"exit_status": 0, "observation": {"owner": owner, "pid": 101 + index,
                  "claim_code": 1 - index, "claim_state": "claimed" if index == 0 else "held_by_other"}}
                 for index, owner in enumerate(owners)]
        paths = acceptance.marker_paths(root, owners[0], module)
        for name, path in paths.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(owners[0] + "\n" + module + "\n" + (key + "\n" if name == "claim" else ""))
        return cases, module, key

    def test_cas_checks_winner_record_and_loser_cleanup(self):
        with self.workspace_temp() as directory:
            root = Path(directory)
            cases, module, key = self.fixture(root)
            acceptance.verify_cas(cases, root, module, key)
            self.assertEqual(cases[0]["markers"]["claim"]["record"],
                             cases[0]["observation"]["owner"] + "\n" + module + "\n" + key + "\n")

    def test_cas_rejects_two_winners(self):
        with self.workspace_temp() as directory:
            root = Path(directory)
            cases, module, key = self.fixture(root)
            cases[1]["observation"]["claim_code"] = 1
            with self.assertRaisesRegex(AssertionError, "one claim winner"):
                acceptance.verify_cas(cases, root, module, key)

    def test_cas_rejects_same_process_identity(self):
        with self.workspace_temp() as directory:
            root = Path(directory)
            cases, module, key = self.fixture(root)
            cases[1]["observation"]["pid"] = cases[0]["observation"]["pid"]
            with self.assertRaisesRegex(AssertionError, "actual process"):
                acceptance.verify_cas(cases, root, module, key)

    def test_cas_rejects_stale_owner_marker_for_loser(self):
        with self.workspace_temp() as directory:
            root = Path(directory)
            cases, module, key = self.fixture(root)
            path = acceptance.marker_paths(root, cases[1]["observation"]["owner"], module)["owner"]
            path.parent.mkdir(parents=True)
            path.write_text("stale ownership")
            with self.assertRaisesRegex(AssertionError, "losing owner"):
                acceptance.verify_cas(cases, root, module, key)

    def test_cas_rejects_wrong_snapshot_key(self):
        with self.workspace_temp() as directory:
            root = Path(directory)
            cases, module, key = self.fixture(root)
            with self.assertRaisesRegex(AssertionError, "owner/module/key"):
                acceptance.verify_cas(cases, root, module, "different-key")

    def test_diagnostic_structure_is_sdn_not_an_opaque_json_record(self):
        lines = acceptance.sdn_lines([{"name": "absfork0", "observation": {"claim_code": -3}}], 2)
        self.assertIn('  - name: "absfork0"', lines)
        self.assertIn("      claim_code: -3", lines)


if __name__ == "__main__":
    unittest.main()

"""Checker-only result validation fixtures; no product or native acceptance is executed."""
import importlib.util
from pathlib import Path
import unittest

SPEC = importlib.util.spec_from_file_location("distinct_cmm_acceptance", Path(__file__).with_name("phase4-cmm-offline-binary-acceptance.py"))
acceptance = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(acceptance)


class DistinctCmmCheckerTests(unittest.TestCase):
    def test_raw_mcp_label_name_does_not_include_lsp_display_colon(self):
        payload = {"count": 2, "symbols": [{"name": "entry", "kind": "label"}, {"name": "value", "kind": "macro"}]}
        acceptance.symbol_payload(payload, "entry", "value")
        payload["symbols"][0]["name"] = "entry:"
        with self.assertRaisesRegex(AssertionError, "label missing"):
            acceptance.symbol_payload(payload, "entry", "value")

    def test_print_completion_requires_actual_label_and_kind(self):
        acceptance.completion({"count": 1, "completions": [{"label": "PRINT", "kind": "command"}]})
        acceptance.completion({"items": [{"label": "PRINT", "kind": 14}]}, True)
        with self.assertRaises(AssertionError):
            acceptance.completion({"count": 1, "completions": [{"label": "PRINT", "kind": "function"}]})

    def test_completion_does_not_accept_inventory_without_matching_result(self):
        with self.assertRaises(AssertionError):
            acceptance.completion({"count": 0, "completions": []})
        with self.assertRaises(AssertionError):
            acceptance.completion({"count": 2, "completions": [{"label": "PRINT", "kind": "command"}]})

    def test_hover_rejects_empty_and_unknown_documentation(self):
        acceptance.hover({"hover": "PRINT - Print a message"})
        for value in ("", "PRINT", "Unknown command: PRINT"):
            with self.assertRaises(AssertionError):
                acceptance.hover({"hover": value})

    def test_validator_requires_separate_positive_and_negative_semantics(self):
        acceptance.validate_cli({"valid": True, "issue_count": 0, "issues": []}, True)
        acceptance.validate_cli({"valid": False, "issue_count": 1, "issues": ["Missing SCREEN.OFF command"]}, False)
        with self.assertRaises(AssertionError):
            acceptance.validate_cli({"valid": False, "issue_count": 1, "issues": ["Unrelated issue"]}, False)

    def test_validator_rejects_string_boolean_and_wrong_issue_count(self):
        with self.assertRaises(AssertionError):
            acceptance.validate_cli({"valid": "true", "issue_count": 0, "issues": []}, True)
        with self.assertRaises(AssertionError):
            acceptance.validate_cli({"valid": True, "issue_count": 1, "issues": []}, True)

    def test_independent_failure_is_preserved_and_does_not_prevent_next_operation(self):
        observations = []
        acceptance.check(observations, "actual_failure", lambda: acceptance.require(False, "actual protocol mismatch"))
        acceptance.check(observations, "independent_success", lambda: acceptance.require(True, "unused"))
        self.assertEqual([value["status"] for value in observations], ["FAIL", "PASS"])
        self.assertIn("actual protocol mismatch", observations[0]["failure"])


if __name__ == "__main__":
    unittest.main()

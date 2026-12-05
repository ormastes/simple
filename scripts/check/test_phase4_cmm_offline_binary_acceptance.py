"""Checker-only result validation fixtures; no product or native acceptance is executed."""
import importlib.util
from pathlib import Path
import unittest
import tempfile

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


class DocumentIsolationSession:
    """Host fixture for the real exercise_lsp checker, not native server evidence."""
    def __init__(self, fault=None):
        self.fault = fault
        self.documents = {}
        self.second_opened = False
        self.second_closed = False
        self.first_uri = None

    def send(self, method, params):
        document = params["textDocument"]
        uri = document["uri"]
        if method == "textDocument/didOpen":
            if self.first_uri is None:
                self.first_uri = uri
            else:
                self.second_opened = True
            self.documents[uri] = document["text"]
        elif method == "textDocument/didChange":
            self.documents[uri] = params["contentChanges"][0]["text"]
        elif method == "textDocument/didClose":
            del self.documents[uri]
            if uri != self.first_uri:
                self.second_closed = True

    def diagnostics(self, uri, version):
        diagnostics = []
        if version == 2:
            diagnostics = [{"code": "CMM1001", "severity": 1,
                "range": {"start": {"line": 1, "character": 0},
                          "end": {"line": 1, "character": 1}}}]
        if self.fault == "stale_close" and uri != self.first_uri and version is None:
            diagnostics = [{"code": "CMM1001"}]
        return {"uri": uri, "version": version, "diagnostics": diagnostics}

    def rpc(self, method, params):
        uri = params["textDocument"]["uri"]
        if method == "textDocument/completion":
            return {"result": {"items": [{"label": "PRINT", "kind": 14}]}}
        if method == "textDocument/hover":
            return {"result": {"contents": {"value": "PRINT - Print a message"}} if uri in self.documents else None}
        if method == "textDocument/codeAction":
            return {"result": [{"kind": "quickfix", "data": {"code": "CMM1001", "autoApply": False,
                "version": 2}, "edit": {"changes": {uri: [{"range": params["range"], "newText": ""}]}}}]}
        if method != "textDocument/definition":
            raise AssertionError("unexpected fixture method " + method)
        if uri != self.first_uri:
            if self.fault == "missing_result":
                return {}
            if self.fault == "foreign_macro":
                return {"result": {"uri": self.first_uri, "range": {"start": {"line": 0}}}}
            return {"result": None}
        if (self.fault == "lose_first_open" and self.second_opened
                or self.fault == "lose_first_close" and self.second_closed):
            return {"result": None}
        return {"result": {"uri": uri, "range": {"start": {"line": 0}}}}


class DocumentIsolationCheckerTests(unittest.TestCase):
    def observations(self, fault=None):
        checks = []
        with tempfile.TemporaryDirectory() as directory:
            acceptance.exercise_lsp(DocumentIsolationSession(fault), Path(directory), "fixture", checks)
        return {check["name"]: check for check in checks}

    def test_positive_two_document_lifecycle(self):
        checks = self.observations()
        self.assertTrue(checks)
        self.assertEqual({check["status"] for check in checks.values()}, {"PASS"})
        for name in ("lsp_second_document_cannot_resolve_foreign_macro",
                     "lsp_first_definition_survives_second_document_open",
                     "lsp_first_definition_survives_second_document_close"):
            self.assertIn(name, checks)

    def test_missing_result_cannot_pass_null_definition(self):
        checks = self.observations("missing_result")
        self.assertEqual(checks["lsp_second_document_cannot_resolve_foreign_macro"]["status"], "FAIL")

    def test_foreign_document_definition_is_rejected(self):
        checks = self.observations("foreign_macro")
        self.assertEqual(checks["lsp_second_document_cannot_resolve_foreign_macro"]["status"], "FAIL")

    def test_second_open_cannot_destroy_first_document(self):
        checks = self.observations("lose_first_open")
        self.assertEqual(checks["lsp_first_definition_survives_second_document_open"]["status"], "FAIL")

    def test_second_close_cannot_destroy_first_document(self):
        checks = self.observations("lose_first_close")
        self.assertEqual(checks["lsp_first_definition_survives_second_document_open"]["status"], "PASS")
        self.assertEqual(checks["lsp_first_definition_survives_second_document_close"]["status"], "FAIL")

    def test_second_close_requires_empty_diagnostics(self):
        checks = self.observations("stale_close")
        self.assertEqual(checks["lsp_second_document_close_clears_own_diagnostics"]["status"], "FAIL")


if __name__ == "__main__":
    unittest.main()

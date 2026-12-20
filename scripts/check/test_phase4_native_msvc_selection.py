"""Focused workflow selection/refusal contracts; no producer or native product."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from types import SimpleNamespace
import unittest


ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / ".github/workflows/t32-tools-build.yml"
ORDINARY_TOOLS = ["cmm_lsp", "t32_mcp", "t32_lsp_mcp", "t32_cli", "simple_mcp_server",
                  "simple_lsp_mcp_server", "simple_test_runner", "simple_build_runner", "serial_mcp", "sj"]
CONFLICTS = ("native_gnu_only", "cross_only", "codec_probe_only",
             "backfill_probe_only", "ledger_probe_only", "cache_admission_probe_only",
             "capture_native_crash", "missing_inventory_only")


class WorkflowInputs(SimpleNamespace):
    def __getattr__(self, name):
        return False


def evaluate_actions_expression(expression, **inputs):
    """Evaluate the actual controlled matrix/job expression's boolean subset."""
    expression = expression.replace("&&", " and ").replace("||", " or ")
    expression = re.sub(r"!(?!=)", "not ", expression)
    expression = expression.replace("github.event.pull_request.labels.*.name", "pull_request_labels")
    return eval(expression.strip(), {"__builtins__": {}}, {
        "inputs": WorkflowInputs(tool="all", **{key: value for key, value in inputs.items() if key != "tool"})
                  if "tool" not in inputs else WorkflowInputs(**inputs),
        "github": SimpleNamespace(event_name="workflow_dispatch"),
        "fromJSON": json.loads, "format": lambda pattern, *values: pattern.format(*values),
        "contains": lambda values, item: item in values,
        "pull_request_labels": [],
    })


def tools_matrix(text, axis, **inputs):
    tools = text.split("\n  tools:\n", 1)[1]
    expression = re.search(r"^        " + axis + r": \$\{\{ (.+) \}\}$", tools, re.M).group(1)
    return evaluate_actions_expression(expression, **inputs)


def job_enabled(text, name, **inputs):
    header = text.split("\n  " + name + ":\n", 1)[1].split("\n    name:", 1)[0]
    expression = re.search(r"^    if: (.+)$", header, re.M).group(1)
    return bool(evaluate_actions_expression(expression, **inputs))


def rendered_msvc_pin_guard(text, **inputs):
    body = text.split("          validate_native_msvc_only_pins() {\n", 1)[1]
    body = body.split("\n          }\n          validate_native_msvc_only_pins", 1)[0]
    body = "validate_native_msvc_only_pins() {\n" + body + "\n}\nvalidate_native_msvc_only_pins\n"
    return re.sub(r"\$\{\{ (.+?) \}\}", lambda match:
        "true" if evaluate_actions_expression(match.group(1), **inputs) else "false", body)


class NativeMsvcSelectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = WORKFLOW.read_text(encoding="utf-8")
        windows_bash = Path("C:/Program Files/Git/usr/bin/bash.exe")
        cls.bash = str(windows_bash) if os.name == "nt" and windows_bash.is_file() else shutil.which("bash")
        if cls.bash is None:
            raise RuntimeError("focused pin-refusal checks require the workflow's Bash interpreter")

    def run_guard(self, *, omit=None, changes=None, enabled=True, **inputs):
        source = "a" * 40
        pins = {"NATIVE_MSVC_ONLY": "1" if enabled else "", "PIN_RUN": "123", "PIN_ARTIFACT": "456",
                "PIN_SOURCE": source, "PIN_ARTIFACT_NAME": "approved-producer-windows-x86_64-msvc-p3-" + source,
                "APPROVED_PRODUCER_SHA256": "b" * 64, "PIN_PHASE": "3",
                "PIN_WORKFLOW": ".github/workflows/windows-build.yml"}
        if omit:
            pins[omit] = ""
        pins.update(changes or {})
        return subprocess.run([self.bash], input=rendered_msvc_pin_guard(self.text, **inputs),
            text=True, env=dict(os.environ, **pins), capture_output=True, timeout=10)

    def test_new_selector_defaults_off_and_selects_only_existing_msvc_row(self):
        block = self.text.split("      native_msvc_only:\n", 1)[1].split("\n      codec_probe_only:", 1)[0]
        self.assertIn("default: false", block)
        self.assertIn("type: boolean", block)
        self.assertEqual(tools_matrix(self.text, "platform", native_msvc_only=True), ["windows-x86_64-msvc"])
        self.assertEqual(tools_matrix(self.text, "tool", native_msvc_only=True), ORDINARY_TOOLS)
        self.assertEqual(tools_matrix(self.text, "tool", native_msvc_only=True, tool="serial_mcp"), ["serial_mcp"])
        self.assertIn("NATIVE_MSVC_ONLY: ${{ inputs.native_msvc_only && '1' || '' }}", self.text)

    def test_false_preserves_default_gnu_cross_and_missing_inventory_selection(self):
        self.assertEqual(tools_matrix(self.text, "platform"),
            ["linux-x86_64", "windows-x86_64", "windows-x86_64-msvc", "windows-x86_64-msvc-to-mingw"])
        self.assertEqual(tools_matrix(self.text, "tool"), ORDINARY_TOOLS)
        self.assertEqual(tools_matrix(self.text, "platform", native_gnu_only=True), ["windows-x86_64"])
        self.assertEqual(tools_matrix(self.text, "platform", cross_only=True), ["windows-x86_64-msvc-to-mingw"])
        self.assertEqual(tools_matrix(self.text, "platform", missing_inventory_only=True), ["windows-x86_64"])
        self.assertEqual(tools_matrix(self.text, "tool", missing_inventory_only=True), ["t32_mcp_server", "mcpgdb"])

    def test_dispatch_input_limit_and_gdb_provider_job_selection(self):
        dispatch = self.text.split("\n  workflow_dispatch:\n", 1)[1].split("\npermissions:", 1)[0]
        inputs = re.findall(r"^      (\w+):$", dispatch, re.M)
        self.assertLessEqual(len(inputs), 25)
        self.assertIn("gdb_provider", re.search(r"^        options: \[(.+)\]$", dispatch, re.M).group(1).split(", "))
        self.assertFalse(job_enabled(self.text, "gdb-provider"))
        self.assertTrue(job_enabled(self.text, "gdb-provider", tool="gdb_provider"))
        for sibling in ("tools", "raw-backfill", "plugin-bundle"):
            with self.subTest(sibling=sibling):
                self.assertFalse(job_enabled(self.text, sibling, tool="gdb_provider"))

    def test_mixed_modes_reach_refusal_without_launching_sibling_jobs(self):
        conflicts = [{name: True} for name in CONFLICTS] + [{"tool": "gdb_provider"}]
        for conflict in conflicts:
            with self.subTest(conflict=conflict):
                flags = {"native_msvc_only": True, **conflict}
                self.assertTrue(job_enabled(self.text, "tools", **flags))
                for sibling in ("gdb-provider", "raw-backfill", "plugin-bundle"):
                    self.assertFalse(job_enabled(self.text, sibling, **flags), sibling)
                result = self.run_guard(**flags)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("requires its own native MSVC tool rows", result.stderr)

    def test_each_artifact_pin_is_required_and_canonical_p3_plus_is_accepted(self):
        for field in ("PIN_RUN", "PIN_ARTIFACT", "PIN_ARTIFACT_NAME", "PIN_SOURCE", "APPROVED_PRODUCER_SHA256", "PIN_PHASE"):
            with self.subTest(missing=field):
                result = self.run_guard(omit=field)
                self.assertEqual(result.returncode, 2)
                self.assertIn("requires all approved MSVC P3+ artifact pins", result.stderr)
        for changes in ({"PIN_PHASE": "2"}, {"PIN_PHASE": "5"},
                        {"PIN_WORKFLOW": ".github/workflows/phase-ladder.yml"},
                        {"PIN_WORKFLOW": "windows-build.yml"},
                        {"PIN_WORKFLOW": ".github/workflows/windows-build.yml@main"},
                        {"PIN_WORKFLOW": "https://github.com/ormastes/simple/.github/workflows/windows-build.yml"}):
            with self.subTest(changes=changes):
                result = self.run_guard(changes=changes)
                self.assertEqual(result.returncode, 2)
                self.assertIn("requires a Phase 3/4 MSVC Windows Build artifact", result.stderr)
        self.assertEqual(self.run_guard().returncode, 0)
        self.assertEqual(self.run_guard(changes={"PIN_PHASE": "4"}).returncode, 0)
        self.assertEqual(self.run_guard(enabled=False, omit="PIN_RUN", cross_only=True).returncode, 0)

    def test_artifact_verification_local_hello_and_sha_gate_remain_in_order(self):
        positions = [self.text.index(name) for name in ("validate_native_msvc_only_pins\n",
            "- name: Verify approved producer artifact metadata", "- name: Download exact approved producer artifact",
            "- name: Verify and restore approved producer bytes", "- name: Resolve a qualified Phase 3 or newer producer")]
        self.assertEqual(positions, sorted(positions))
        resolver = self.text.split("- name: Resolve a qualified Phase 3 or newer producer", 1)[1].split("\n      - name:", 1)[0]
        self.assertIn("export SIMPLE_BOOTSTRAP_COMPILER=local", resolver)
        self.assertIn('--platform "$PRODUCER_PLATFORM" --min-phase 3', resolver)
        self.assertIn('"$producer_sha" != "$APPROVED_PRODUCER_SHA256"', resolver)

    def test_distinct_concurrency_and_exact_always_uploaded_cache_root(self):
        group = re.search(r"^  group: (.+)$", self.text, re.M).group(1)
        self.assertIn("${{ inputs.native_msvc_only || false }}", group)
        upload = self.text.split("- name: Retain exact binaries and terminal evidence", 1)[1].split("\n  raw-backfill:", 1)[0]
        self.assertIn("if: always()", upload)
        paths = upload.split("          path: |\n", 1)[1].split("          include-hidden-files:", 1)[0]
        paths = [line.strip() for line in paths.splitlines() if line.strip()]
        self.assertEqual(paths.count("build/phase4-tools/cache"), 1)
        self.assertNotIn("build/phase4-tools", paths)
        self.assertFalse(any("HOME" in path or "USERPROFILE" in path or "/../" in path for path in paths))


if __name__ == "__main__":
    unittest.main()

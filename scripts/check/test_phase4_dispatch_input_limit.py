"""Dispatch API migration contracts; no compiler, producer, or native execution."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import unittest

from test_phase4_native_msvc_selection import (
    ORDINARY_TOOLS, WORKFLOW, evaluate_actions_expression, job_enabled, tools_matrix,
)


CONFLICTS = ("native_msvc_only", "native_gnu_only", "gdb_provider_only",
             "missing_inventory_only", "codec_probe_only", "backfill_probe_only",
             "ledger_probe_only", "cache_admission_probe_only", "capture_native_crash")
PIN_INPUTS = ("producer_ref", "producer_sha256", "producer_run", "producer_artifact_id",
              "producer_artifact_name", "producer_source", "producer_phase", "producer_workflow",
              "gdb_provider_run", "gdb_provider_artifact_id", "gdb_provider_artifact_name",
              "gdb_provider_source", "gdb_provider_manifest_sha256", "gdb_provider_tree_sha256")


class DispatchInputLimitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = WORKFLOW.read_text(encoding="utf-8")

    def test_supported_schema_and_explicit_choice_migration(self):
        declaration = self.text.split("    inputs:\n", 1)[1].split("\npermissions:", 1)[0]
        names = re.findall(r"^      ([a-z][a-z0-9_]*):$", declaration, re.M)
        self.assertEqual(len(names), 25)
        self.assertEqual(len(set(names)), 25)
        self.assertNotIn("coff_probe_only", self.text)
        self.assertTrue(set(PIN_INPUTS).issubset(names))
        choice = declaration.split("      tool:\n", 1)[1].split("\n      missing_inventory_only:", 1)[0]
        self.assertIn("default: all", choice)
        self.assertIn("type: choice", choice)
        choices = re.search(r"options: \[(.+)\]", choice).group(1).split(", ")
        self.assertEqual(choices, ["all", *ORDINARY_TOOLS, "t32_mcp_server", "mcpgdb", "coff_probe"])

    def test_ordinary_tools_keep_all_supported_platform_selections(self):
        modes = [({}, ["linux-x86_64", "windows-x86_64", "windows-x86_64-msvc", "windows-x86_64-msvc-to-mingw"]),
                 ({"native_gnu_only": True}, ["windows-x86_64"]),
                 ({"native_msvc_only": True}, ["windows-x86_64-msvc"]),
                 ({"cross_only": True}, ["windows-x86_64-msvc-to-mingw"])]
        for flags, platforms in modes:
            for tool in ["all", *ORDINARY_TOOLS]:
                with self.subTest(flags=flags, tool=tool):
                    self.assertEqual(tools_matrix(self.text, "platform", tool=tool, **flags), platforms)
                    self.assertEqual(tools_matrix(self.text, "tool", tool=tool, **flags),
                                     ORDINARY_TOOLS if tool == "all" else [tool])
        for tool in ["all", "t32_mcp_server", "mcpgdb"]:
            flags = dict(missing_inventory_only=True, tool=tool)
            self.assertEqual(tools_matrix(self.text, "platform", **flags), ["windows-x86_64"])
            self.assertEqual(tools_matrix(self.text, "tool", **flags),
                             ["t32_mcp_server", "mcpgdb"] if tool == "all" else [tool])

    def test_existing_diagnostics_keep_their_rows(self):
        for selector, tools, platforms in [
            ("codec_probe_only", ["codec-probe"], ["windows-x86_64-msvc-to-mingw"]),
            ("ledger_probe_only", ["ledger-probe"], ["windows-x86_64-msvc", "windows-x86_64-msvc-to-mingw"]),
            ("cache_admission_probe_only", ["ledger-probe"], ["windows-x86_64-msvc", "windows-x86_64-msvc-to-mingw"]),
        ]:
            self.assertEqual(tools_matrix(self.text, "tool", **{selector: True}), tools)
            self.assertEqual(tools_matrix(self.text, "platform", **{selector: True}), platforms)
        self.assertTrue(job_enabled(self.text, "gdb-provider", gdb_provider_only=True))
        self.assertTrue(job_enabled(self.text, "raw-backfill", backfill_probe_only=True))
        self.assertTrue(job_enabled(self.text, "plugin-bundle"))

    def test_coff_native_and_cross_modes_keep_identity_and_step_gates(self):
        for cross, platforms in [(False, ["windows-x86_64-msvc", "windows-x86_64-msvc-to-mingw"]),
                                 (True, ["windows-x86_64-msvc-to-mingw"])]:
            flags = dict(tool="coff_probe", cross_only=cross)
            self.assertEqual(tools_matrix(self.text, "platform", **flags), platforms)
            self.assertEqual(tools_matrix(self.text, "tool", **flags), ["coff-writer-probe"])
            self.assertTrue(job_enabled(self.text, "tools", **flags))
            for sibling in ("gdb-provider", "raw-backfill", "plugin-bundle"):
                self.assertFalse(job_enabled(self.text, sibling, **flags))
        for name in ("Verify COFF diagnostic checker", "Compile COFF writer probe and execute genuine object fixtures"):
            step = self.text.split("- name: " + name + "\n", 1)[1]
            expression = re.search(r"^        if: (.+)$", step, re.M).group(1)
            self.assertTrue(evaluate_actions_expression(expression, tool="coff_probe"))
            self.assertFalse(evaluate_actions_expression(expression, tool="all"))
        step = self.text.split("- name: Build and accept every native tool\n", 1)[1]
        expression = re.search(r"^        if: (.+)$", step, re.M).group(1)
        expression = expression.replace("matrix.tool", "inputs.matrix_tool")
        self.assertFalse(evaluate_actions_expression(expression, tool="coff_probe", matrix_tool="coff-writer-probe"))

    def test_all_nine_mixed_coff_selectors_fail_before_build(self):
        windows_bash = Path("C:/Program Files/Git/usr/bin/bash.exe")
        bash = str(windows_bash) if os.name == "nt" and windows_bash.is_file() else shutil.which("bash")
        self.assertIsNotNone(bash, "Workflow Bash interpreter required")
        guard = self.text.split("          if [ '${{ (inputs.tool == 'coff_probe') }}'", 1)[1]
        guard = "if [ '${{ (inputs.tool == 'coff_probe') }}'" + guard.split("\n          fi", 1)[0] + "\nfi\n"
        for selector in CONFLICTS:
            flags = dict(tool="coff_probe", **{selector: True})
            with self.subTest(selector=selector):
                self.assertTrue(job_enabled(self.text, "tools", **flags))
                for sibling in ("gdb-provider", "raw-backfill", "plugin-bundle"):
                    self.assertFalse(job_enabled(self.text, sibling, **flags))
                rendered = re.sub(r"\$\{\{ (.+?) \}\}", lambda match:
                    "true" if evaluate_actions_expression(match.group(1), **flags) else "false", guard)
                result = subprocess.run([bash], input=rendered, text=True, capture_output=True, timeout=10)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("tool=coff_probe accepts only", result.stderr)

    def test_concurrency_and_identity_pin_consumers_are_preserved(self):
        group = re.search(r"^  group: (.+)$", self.text, re.M).group(1)
        self.assertIn("${{ inputs.tool || 'all' }}", group)
        self.assertIn("${{ (inputs.tool == 'coff_probe') || false }}", group)
        for name in PIN_INPUTS:
            self.assertGreaterEqual(self.text.count("inputs." + name), 1, name)
        for mapping in ("PIN_RUN: ${{ inputs.producer_run || '' }}",
                        "PIN_ARTIFACT: ${{ inputs.producer_artifact_id || '' }}",
                        "GDB_PIN_TREE_SHA256: ${{ inputs.gdb_provider_tree_sha256 || '' }}",
                        "GDB_PIN_MANIFEST_SHA256: ${{ inputs.gdb_provider_manifest_sha256 || '' }}"):
            self.assertIn(mapping, self.text)
        for command in ("phase4-approved-producer-artifact.py metadata", "phase4-approved-producer-artifact.py restore",
                        "phase4-gdb-provider-artifact.py metadata", "phase4-gdb-provider-artifact.py verify"):
            self.assertIn(command, self.text)


if __name__ == "__main__":
    unittest.main()

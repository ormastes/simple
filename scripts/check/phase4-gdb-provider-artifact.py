#!/usr/bin/env python3
"""Bind the private GDB dependency to one successful immutable Actions artifact.

This checks dependency provenance; it does not admit a Simple compiler or debugger.
"""
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def require(condition, message):
    if not condition:
        raise SystemExit("GDB provider artifact: " + message)


def main():
    pins = {key: os.environ.get("GDB_PIN_" + key, "") for key in
            ("RUN", "ARTIFACT", "SOURCE", "NAME", "MANIFEST_SHA256", "TREE_SHA256")}
    for key in ("RUN", "ARTIFACT"):
        require(re.fullmatch(r"[1-9][0-9]*", pins[key]), "required " + key)
    require(re.fullmatch(r"[0-9a-f]{40}", pins["SOURCE"]), "required source SHA")
    for key in ("MANIFEST_SHA256", "TREE_SHA256"):
        require(re.fullmatch(r"[0-9a-f]{64}", pins[key]), "required " + key)
    require(re.fullmatch(r"[A-Za-z0-9_.-]+", pins["NAME"]), "required artifact name")
    root = Path("build/phase4-tools")
    evidence = root / "evidence"
    evidence.mkdir(parents=True, exist_ok=True)
    text = 'schema: "phase4-gdb-provider-artifact-v1"\n' + "".join(
        key.lower() + ": " + json.dumps(value) + "\n" for key, value in pins.items())
    text += "consumer_source: " + json.dumps(os.environ["GITHUB_SHA"]) + "\n"
    receipt = evidence / "gdb-provider-artifact.sdn"
    if sys.argv[1:] == ["metadata"]:
        def api(suffix, name):
            result = subprocess.run(["gh", "api", "repos/" + os.environ["GITHUB_REPOSITORY"] + suffix],
                                    capture_output=True, timeout=90)
            require(result.returncode == 0, "metadata request failed: " + name)
            require(len(result.stdout) <= 4 * 1024 * 1024, "oversized Actions metadata")
            (evidence / (name + ".json")).write_bytes(result.stdout)
            return json.loads(result.stdout)
        artifact = api("/actions/artifacts/" + pins["ARTIFACT"], "gdb-provider-artifact-api")
        run = api("/actions/runs/" + pins["RUN"], "gdb-provider-run-api")
        require(artifact.get("id") == int(pins["ARTIFACT"]) and not artifact.get("expired", True), "artifact identity/expiry")
        require(artifact.get("name") == pins["NAME"], "artifact name mismatch")
        require(artifact.get("workflow_run", {}).get("id") == int(pins["RUN"]) and
                artifact.get("workflow_run", {}).get("head_sha") == pins["SOURCE"], "artifact lineage mismatch")
        require(run.get("head_sha") == pins["SOURCE"] and run.get("status") == "completed" and
                run.get("conclusion") == "success", "provider run not successful at pinned source")
        require(run.get("path") == ".github/workflows/t32-tools-build.yml", "provider workflow mismatch")
        receipt.write_text(text, encoding="utf-8")
    elif sys.argv[1:] == ["verify"]:
        require(receipt.is_file() and receipt.read_text(encoding="utf-8") == text, "metadata receipt missing or pins changed")
        spec = importlib.util.spec_from_file_location("pinned_gdb_owner", Path(__file__).with_name("phase4-gdb-provider.py"))
        owner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(owner)
        manifest = root / "pinned-gdb/windows-x86_64-gnu-gdb/provider.sdn"
        data = owner.read_provider(manifest, pins["MANIFEST_SHA256"], pins["TREE_SHA256"])
        require(data["source"] == pins["SOURCE"] and str(data["run"]) == pins["RUN"], "provider manifest lineage mismatch")
        receipt.write_text(text + 'full_tree_verified: true\nqualification: "private-gdb-version-mi2-only"\n', encoding="utf-8")
    else:
        raise SystemExit("usage: phase4-gdb-provider-artifact.py metadata|verify")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Bind a compiler dependency to an explicitly approved immutable GitHub artifact.

This does not admit changed compiler source or a full backfill capsule.
GitHub JSON is used only for the Actions API interoperability boundary.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def require(condition, message):
    if not condition:
        raise SystemExit("approved producer artifact: " + message)


def main():
    run, artifact, source, digest, phase = [os.environ.get("PIN_" + key, "") for key in
                                            ("RUN", "ARTIFACT", "SOURCE", "SHA256", "PHASE")]
    require(re.fullmatch(r"[1-9][0-9]*", run), "required run ID")
    require(re.fullmatch(r"[1-9][0-9]*", artifact), "required artifact ID")
    require(re.fullmatch(r"[0-9a-f]{40}", source), "required full source SHA")
    require(re.fullmatch(r"[0-9a-f]{64}", digest), "required binary SHA256")
    require(phase in ("3", "4"), "phase must be 3 or 4")
    platform = os.environ.get("PIN_PLATFORM", "")
    workflow = os.environ.get("PIN_WORKFLOW", "")
    artifact_name = os.environ.get("PIN_ARTIFACT_NAME", "")
    require(platform in ("windows-x86_64", "windows-x86_64-msvc", "linux-x86_64"), "unsupported platform")
    require(re.fullmatch(r"[.]github/workflows/[A-Za-z0-9_-]+[.]yml", workflow), "required workflow path")
    require(re.fullmatch(r"[A-Za-z0-9_.-]+", artifact_name), "required artifact name")
    root = Path(os.environ.get("PIN_ROOT", "build/phase4-tools"))
    evidence = root / "evidence"
    evidence.mkdir(parents=True, exist_ok=True)
    pin_text = (
        "schema: approved-producer-artifact-v1\nrun: " + run + "\nartifact_id: " + artifact +
        "\nproducer_source: " + source + "\nproducer_sha256: " + digest + "\nphase: " + phase +
        "\nconsumer_source: " + os.environ["GITHUB_SHA"] +
        "\nplatform: " + platform + "\nworkflow: " + workflow + "\nartifact_name: " + artifact_name +
        "\nrole: program-builder-dependency\nmetadata_verified: true\n")
    receipt = evidence / "approved-producer-artifact.sdn"
    if sys.argv[1:] == ["metadata"]:
        repo = os.environ["GITHUB_REPOSITORY"]
        def api(suffix):
            result = subprocess.run(["gh", "api", "repos/" + repo + suffix],
                                    capture_output=True, text=True, timeout=90)
            require(result.returncode == 0, "Actions metadata request failed, exit=" + str(result.returncode))
            return json.loads(result.stdout)
        row = api("/actions/artifacts/" + artifact)
        producer = api("/actions/runs/" + run)
        require(row.get("id") == int(artifact) and not row.get("expired", True), "artifact identity/expiry")
        require(row.get("workflow_run", {}).get("id") == int(run), "artifact run mismatch")
        require(row.get("workflow_run", {}).get("head_sha") == source, "artifact source mismatch")
        require(producer.get("head_sha") == source and producer.get("status") == "completed", "producer run source/finality")
        require(producer.get("conclusion") == "success", "producer run did not succeed")
        require(producer.get("path") == workflow, "producer workflow mismatch")
        require(row.get("name") == artifact_name, "artifact name mismatch")
        receipt.write_text(pin_text)
    elif sys.argv[1:] == ["restore"]:
        require(receipt.is_file() and receipt.read_text() == pin_text, "metadata receipt missing or pins changed")
        handoff = root / "pinned-producer" / (platform + "-p" + phase)
        binary = handoff / ("simple.exe" if platform.startswith("windows-") else "simple")
        require(not handoff.is_symlink() and not binary.is_symlink() and not (handoff / "PHASE").is_symlink(), "symlink handoff rejected")
        require((handoff / "PHASE").read_text().strip() == phase, "handoff phase mismatch")
        require(binary.is_file() and hashlib.sha256(binary.read_bytes()).hexdigest() == digest, "binary hash mismatch")
        target = root / "lane" / ("stage" + phase)
        require(not target.exists(), "producer lane already populated")
        shutil.copytree(handoff, target)
        require(hashlib.sha256((target / binary.name).read_bytes()).hexdigest() == digest, "copied binary hash mismatch")
        receipt.write_text(pin_text + "bytes_verified: true\n")
    else:
        raise SystemExit("usage: phase4-approved-producer-artifact.py metadata|restore")


if __name__ == "__main__":
    main()
